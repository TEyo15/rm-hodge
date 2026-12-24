import pickle, mpmath as mp, cypari2
exec(open('order.py').read().split("R=rel(P)")[0])
B=[P[i] for i in (1,3,4,5,6,7)]
s13=mp.sqrt(13)
rows=[]
for j in range(6):
    R=rel([s13*B[j]]+B,C=10**17)
    for c in range(7):
        col=[int(R[i,c]) for i in range(9)]
        if abs(col[0])==1 and abs(col[7])<5 and abs(col[8])<5:
            sgn=col[0]; rows.append([-sgn*v for v in col[1:7]]); break
M=pari.matrix(6,6,[x for r in rows for x in r])   # sqrt13 * B_j = sum_i M[j,i] B_i
print('M=',M)
print('M^2 =',M*M)
print('(I+M) mod 2 =', (M+pari.matid(6))%2)
# Riemann relations: integer symmetric G with sum G_jk B_j B_k = 0
prods=[]; idx=[]
for j in range(6):
    for k in range(j,6):
        prods.append(B[j]*B[k]*(1 if j==k else 2)); idx.append((j,k))
R=rel(prods,C=10**15)
good=[]
for c in range(len(prods)):
    col=[int(R[i,c]) for i in range(len(prods)+2)]
    if abs(col[-1])<50 and abs(col[-2])<50: good.append(col[:-2])
print('number of quadratic relations found:',len(good))
Gs=[]
for g in good:
    G=pari.matrix(6,6)
    for (j,k),v in zip(idx,g): G[j,k]=v; G[k,j]=v
    Gs.append(G)
    # signature via B conj positivity
    herm=sum(int(G[j,k])*B[j]*mp.conj(B[k]) for j in range(6) for k in range(6))
    print(' det',pari.matdet(G),' sig',pari.qfsign(G),' (w,wbar)=',mp.nstr(herm,8))
pickle.dump({'M':[[int(M[i,j]) for j in range(6)] for i in range(6)],'G':[[[int(G[i,j]) for j in range(6)] for i in range(6)] for G in Gs]},open('MG.pkl','wb'))
