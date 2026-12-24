import pickle, mpmath as mp, cypari2, itertools
exec(open('order.py').read().split("R=rel(P)")[0])
B=[P[i] for i in (1,3,4,5,6,7)]
M=pari.matrix(6,6,[x for r in pickle.load(open('MG.pkl','rb'))['M'] for x in r])
idx=[(j,k) for j in range(6) for k in range(j,6)]
def symm(v):
    G=pari.matrix(6,6)
    for (j,k),x in zip(idx,v): G[j,k]=x; G[k,j]=x
    return G
# linear map v -> entries of G*M - M~*G
rows=[]
basisG=[symm([1 if t==s else 0 for t in range(21)]) for s in range(21)]
A=pari.matrix(36,21,[ ((basisG[s]*M-M.mattranspose()*basisG[s])[i//6,i%6]) for i in range(36) for s in range(21)])
K=pari.matkerint(A); d=int(pari.matsize(K)[1]); print('self-adjoint forms: dim',d)
forms=[symm([K[t,c] for t in range(21)]) for c in range(d)]
vals=[sum(int(F[j,k])*B[j]*B[k] for j in range(6) for k in range(6)) for F in forms]
R=rel(vals,C=10**16)
rels=[]
for c in range(d):
    col=[int(R[i,c]) for i in range(d+2)]
    if abs(col[-1])<20 and abs(col[-2])<20: rels.append(col[:d])
print('Riemann relations among self-adjoint forms:',len(rels))
Gs=[]
for r in rels:
    G=sum((r[c]*forms[c] for c in range(d)), pari.matrix(6,6))
    g=pari.content(G); 
    herm=sum(int(G[j,k])*B[j]*mp.conj(B[k]) for j in range(6) for k in range(6))
    print(' content',g,' det',pari.matdet(G),' sig',pari.qfsign(G),' (w,wbar)',mp.nstr(mp.re(herm),8))
    Gs.append(G)
pickle.dump([[[int(G[i,j]) for j in range(6)] for i in range(6)] for G in Gs],open('Gs.pkl','wb'))
