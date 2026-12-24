import pickle, mpmath as mp, cypari2
mp.mp.dps=45
pari=cypari2.Pari(); pari.set_real_precision(45); pari.allocatemem(10**9)
P=[z for z in pickle.load(open('module.pkl','rb'))['P'] if abs(z)>1e-15]
def rel(vals,C=10**16):
    n=len(vals)
    rows=[]
    M=pari.matrix(n+2,n)
    for j,z in enumerate(vals):
        for i in range(n): M[i,j]=1 if i==j else 0
        M[n,j]=pari(mp.nstr(mp.re(z)*C,40)).round(); M[n+1,j]=pari(mp.nstr(mp.im(z)*C,40)).round()
    U=pari.qflll(M)
    return M*U
R=rel(P)
n=len(P)
print('LLL on period module generators (cols: coefficients, last two rows: scaled embedding)')
for j in range(n):
    col=[int(R[i,j]) for i in range(n+2)]
    print(col[:n], col[n:])

B=[P[i] for i in (1,3,4,5,6,7)]
s13=mp.sqrt(13)
for name,alpha in [('sqrt13',s13),('-sqrt13',-s13),('(1+sqrt13)/2',(1+s13)/2),('(1-sqrt13)/2',(1-s13)/2)]:
    print('==',name)
    for j in range(6):
        R=rel([alpha*B[j]]+B,C=10**17)
        best=None
        for c in range(7):
            col=[int(R[i,c]) for i in range(9)]
            if col[0]!=0 and abs(col[7])<5 and abs(col[8])<5:
                if best is None or abs(col[0])<abs(best[0]): best=col
        print(' B%d:'%j, best)
