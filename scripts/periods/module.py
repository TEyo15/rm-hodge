import pickle, mpmath as mp, cypari2
mp.mp.dps=45
pari=cypari2.Pari(); pari.set_real_precision(40); pari.allocatemem(10**9)
d=pickle.load(open('tubes.pkl','rb'))
res=d['res']
# variables: gamma_i = n_i A0 + m_i B0 for loop i; boundary sum (M_i - 1)gamma_i ; period sum n_i IA_i + m_i IB_i
# M acts: A_end = M[0][0] A0 + M[0][1] B0 ; transport is linear: gamma=(n,m) -> n*A_end + m*B_end
cols=[]; per=[]
for (s,M,IA,IB) in res:
    # gamma=A0: boundary = A_end - A0 = (M00-1, M01) ; gamma=B0: (M10, M11-1)
    cols.append([M[0][0]-1,M[0][1]]); per.append(IA)
    cols.append([M[1][0],M[1][1]-1]); per.append(IB)
Bmat=pari.matrix(2,len(cols),[cols[j][i] for i in range(2) for j in range(len(cols))])
K=pari.matkerint(Bmat)     # columns: integer kernel
n=len(cols); k=int(pari.matsize(K)[1])
print('kernel rank',k)
P=[]
for j in range(k):
    z=mp.mpc(0)
    for i in range(n): z+=int(K[i,j])*per[i]
    P.append(z)
pickle.dump({'P':P,'K':[[int(K[i,j]) for i in range(n)] for j in range(k)]},open('module.pkl','wb'))
for z in P: print(mp.nstr(z,20))
