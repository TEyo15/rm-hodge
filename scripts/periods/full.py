import pickle, mpmath as mp, cypari2
mp.mp.dps=45
pari=cypari2.Pari(); pari.set_real_precision(45); pari.allocatemem(10**9)
T=pickle.load(open('thimbles.pkl','rb'))
gens=[]  # (boundary vector, period)
for key,(s,mode,IA,IB,dv) in T.items():
    if mode=='lin':
        g1,g2=dv; gens.append(((g1,g2), -(g1*IA+g2*IB)))
    else:
        gens.append(((1,0),-IA)); gens.append(((0,1),-IB))
n=len(gens)
Bm=pari.matrix(2,n,[gens[j][0][i] for i in range(2) for j in range(n)])
K=pari.matkerint(Bm); k=int(pari.matsize(K)[1])
P=[]
for c in range(k):
    z=sum(int(K[i,c])*gens[i][1] for i in range(n)); P.append(z)
tub=[z for z in pickle.load(open('module.pkl','rb'))['P'] if abs(z)>1e-15]
def rel(vals,C=10**16):
    n=len(vals); M=pari.matrix(n+2,n)
    for j,z in enumerate(vals):
        for i in range(n): M[i,j]=1 if i==j else 0
        M[n,j]=pari(mp.nstr(mp.re(z)*C,40)).round(); M[n+1,j]=pari(mp.nstr(mp.im(z)*C,40)).round()
    return M*pari.qflll(M)
allv=[z for z in P if abs(z)>1e-15]
print('thimble combos (nonzero):',len(allv))
R=rel(allv)
m=len(allv)
for c in range(m):
    col=[int(R[i,c]) for i in range(m+2)]; print(col)
pickle.dump({'thimbleP':allv,'tubeP':tub},open('full.pkl','wb'))
