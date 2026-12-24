import pickle, mpmath as mp, cypari2
mp.mp.dps=45
pari=cypari2.Pari(); pari.set_real_precision(45); pari.allocatemem(10**9)
d=pickle.load(open('full.pkl','rb')); th=d['thimbleP']; tub=d['tubeP']
C=10**16
def embed(vals):
    n=len(vals); M=pari.matrix(n+2,n)
    for j,z in enumerate(vals):
        for i in range(n): M[i,j]=1 if i==j else 0
        M[n,j]=pari(mp.nstr(mp.re(z)*C,40)).round(); M[n+1,j]=pari(mp.nstr(mp.im(z)*C,40)).round()
    return M
def basis_of(vals):
    # Z-basis of the module spanned by vals (rank 6): LLL, drop relations, then take the 6 vectors spanning
    M=embed(vals); U=pari.qflll(M); R=M*U; n=len(vals)
    rels=[c for c in range(n) if abs(int(R[n,c]))<20 and abs(int(R[n+1,c]))<20]
    # module generators modulo relations: use HNF on integer coordinates? simpler: the image of U's non-relation columns
    keep=[c for c in range(n) if c not in rels]
    B=[sum(int(U[i,c])*vals[i] for i in range(n)) for c in keep]
    return B,len(rels)
allv=th+tub
B,nr=basis_of(allv)
print('combined: generators',len(allv),'relations',nr,'basis size',len(B))
Bt,_=basis_of(th); Bu,_=basis_of(tub)
def coords_in(z,B):
    M=embed([z]+B); R=M*pari.qflll(M); n=len(B)+1
    for c in range(n):
        col=[int(R[i,c]) for i in range(n+2)]
        if col[0]!=0 and abs(col[n])<20 and abs(col[n+1])<20: return col[:n]
    return None
print('index checks: each basis vector of thimble module and tube module in combined basis:')
for name,BB in [('thimble',Bt),('tube',Bu)]:
    rows=[]
    for z in BB:
        c=coords_in(z,B); rows.append([-x*c[0] for x in c[1:]] if abs(c[0])==1 else ('coef',c))
    if all(isinstance(r,list) for r in rows):
        Mx=pari.matrix(6,6,[x for r in rows for x in r]); print(name,'index in combined =',abs(pari.matdet(Mx)))
    else: print(name,rows)
pickle.dump(B,open('basis_full.pkl','wb'))
s13=mp.sqrt(13)
for name,alpha in [('sqrt13',s13),('(1+sqrt13)/2',(1+s13)/2)]:
    ok=[]; rows=[]
    for z in B:
        c=coords_in(alpha*z,B); ok.append(c[0]); rows.append(c)
    print(name,'leading coefficients needed:',ok)
