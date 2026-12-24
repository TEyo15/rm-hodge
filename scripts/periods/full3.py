import pickle, mpmath as mp, cypari2
mp.mp.dps=45
pari=cypari2.Pari(); pari.set_real_precision(45); pari.allocatemem(10**9)
d=pickle.load(open('full.pkl','rb')); th=d['thimbleP']; tub=d['tubeP']
def rel(vals,C):
    n=len(vals); M=pari.matrix(n+2,n)
    for j,z in enumerate(vals):
        for i in range(n): M[i,j]=1 if i==j else 0
        M[n,j]=pari(mp.nstr(mp.re(z)*C,40)).round(); M[n+1,j]=pari(mp.nstr(mp.im(z)*C,40)).round()
    R=M*pari.qflll(M)
    out=[]
    for c in range(n):
        col=[int(R[i,c]) for i in range(n+2)]; out.append(col)
    return out
Bt=th[2:8]
def express(z,B,C=10**14):
    for col in rel([z]+B,C):
        if col[0]!=0 and abs(col[-1])<50 and abs(col[-2])<50 and max(abs(x) for x in col[:-2])<10**4:
            return col[:-2]
    return None
print('residual scale check of thimble relations at C=1e14:')
for col in rel(th,10**14)[:3]: print(' ',col)
print('tube periods in thimble basis:')
rows=[]
for z in tub:
    c=express(z,Bt); print(' ',c)
s13=mp.sqrt(13)
for name,alpha in [('sqrt13',s13),('(1+sqrt13)/2',(1+s13)/2)]:
    print(name)
    Mx=[]
    for z in Bt:
        c=express(alpha*z,Bt); print('  ',c); Mx.append(c)
pickle.dump({'Bt':Bt},open('Bt.pkl','wb'))
