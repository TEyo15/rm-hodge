import pickle, mpmath as mp, cypari2
mp.mp.dps=45
pari=cypari2.Pari(); pari.set_real_precision(45); pari.allocatemem(10**9)
exec(open('full3.py').read().split("Bt=th[2:8]")[0])
B=pickle.load(open('Bt.pkl','rb'))['Bt']
exec("def express(z,B,C=10**14):\n    for col in rel([z]+B,C):\n        if col[0]!=0 and abs(col[-1])<50 and abs(col[-2])<50 and max(abs(x) for x in col[:-2])<10**4:\n            return col[:-2]\n    return None")
s13=mp.sqrt(13); rows=[]
for z in B:
    c=express(s13*z,B); rows.append([-c[0]*x for x in c[1:]])
M=pari.matrix(6,6,[x for r in rows for x in r]); print('M^2=13 I?', M*M==13*pari.matid(6))
print('(I+M) mod 2:', (M+pari.matid(6))%2)
idx=[(j,k) for j in range(6) for k in range(j,6)]
def symm(v):
    G=pari.matrix(6,6)
    for (j,k),x in zip(idx,v): G[j,k]=x; G[k,j]=x
    return G
basisG=[symm([1 if t==s else 0 for t in range(21)]) for s in range(21)]
A=pari.matrix(36,21,[((basisG[s]*M-M.mattranspose()*basisG[s])[i//6,i%6]) for i in range(36) for s in range(21)])
K=pari.matkerint(A); dd=int(pari.matsize(K)[1])
forms=[symm([K[t,c] for t in range(21)]) for c in range(dd)]
vals=[sum(int(F[j,k])*B[j]*B[k] for j in range(6) for k in range(6)) for F in forms]
good=[c[:-2] for c in rel(vals,10**13) if abs(c[-1])<20 and abs(c[-2])<20]
print('Riemann self-adjoint relations:',len(good))
Gs=[]
for r in good:
    G=sum((r[c]*forms[c] for c in range(dd)),pari.matrix(6,6))
    herm=sum(int(G[j,k])*B[j]*mp.conj(B[k]) for j in range(6) for k in range(6))
    print(' det',pari.matdet(G),'sig',pari.qfsign(G),'(w,wbar)',mp.nstr(mp.re(herm),6),'content',pari.content(G),'diag parity',[int(G[i,i])%2 for i in range(6)])
    Gs.append(G)
# search small combos a*G1+b*G2 with sig (2,4), (w,wbar)>0
G1,G2=Gs[0],Gs[1]
res=[]
for a in range(-6,7):
    for bb in range(-6,7):
        if (a,bb)==(0,0): continue
        G=a*G1+bb*G2
        sg=pari.qfsign(G)
        if [int(sg[0]),int(sg[1])]!=[2,4]: continue
        herm=sum(int(G[j,k])*B[j]*mp.conj(B[k]) for j in range(6) for k in range(6))
        if mp.re(herm)<=0: continue
        res.append((abs(int(pari.matdet(G))),a,bb,int(pari.content(G))))
res.sort(); print('smallest |det| forms with sig (2,4), positive on w:',res[:8])
