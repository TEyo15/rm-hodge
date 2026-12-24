# Fast tr(F^k|T) = sum_{P in P^2(F_q)} chi(f(P)) for f = Q1(y,z)Q2(x,z)Q3(x,y) via FFT correlation.
import numpy as np, sys
def field(p,k):
    q=p**k
    if k>1:
        import cypari2; pari=cypari2.Pari(); pari.allocatemem(10**9)
        e=pari('my(a=ffgen(%d^%d,\'a),g=ffprimroot(a),c=a^0,v=vector(%d));for(i=1,%d,v[i]=subst(lift(c.pol),\'a,%d);c*=g);v'%(p,k,q-1,q-1,p))
        return q,np.array([int(t) for t in e],dtype=np.int64)
    if k==1:
        # primitive root
        for g in range(2,p):
            if all(pow(g,(p-1)//r,p)!=1 for r in set(f for f in range(2,p) if (p-1)%f==0 and all(f%d for d in range(2,int(f**0.5)+1)))):
                break
        e=np.zeros(q-1,dtype=np.int64); c=1
        for i in range(q-1): e[i]=c; c=c*g%p
        return q,e
    import itertools
    for coeffs in itertools.product(range(p),repeat=k):
        if coeffs[0]==0: continue
        poly=np.array(coeffs,dtype=np.int64); pw=p**np.arange(k)
        cur=np.zeros(k,dtype=np.int64); cur[0]=1
        e=np.zeros(q-1,dtype=np.int64); ok=True
        for i in range(q-1):
            code=int((cur*pw).sum()); e[i]=code
            if i>0 and code==1: ok=False;break
            top=cur[-1]; cur=np.concatenate(([0],cur[:-1])); cur=(cur-top*poly)%p
        if ok: return q,e
def trace(p,k,forms):
    q,e=field(p,k); pw=p**np.arange(k)
    log=np.full(q,-1,dtype=np.int64); log[e]=np.arange(q-1)
    dig=(np.arange(q)[:,None]//pw[None,:])%p
    chi=np.where(log<0,0,np.where(log%2==0,1,-1))
    def mul(u,v):
        lu,lv=log[u],log[v]; return np.where((lu<0)|(lv<0),0,e[(lu+lv)%(q-1)])
    def lin(terms):
        acc=0
        for c,u in terms: acc=acc+(c%p)*dig[u]
        return ((acc%p)*pw).sum(-1)
    allel=np.arange(q); one=np.ones(q,dtype=np.int64); zero=np.zeros(q,dtype=np.int64)
    def form(a,b,c,u,v): return lin([(a,mul(u,u)),(b,mul(u,v)),(c,mul(v,v))])
    (A1,B1,C1),(A2,B2,C2),(A3,B3,C3)=forms   # Q1(y,z), Q2(x,z), Q3(x,y)
    chi1=chi[form(A1,B1,C1,allel,one)]   # chi(Q1(y,1)) indexed by y
    chi2=chi[form(A2,B2,C2,allel,one)]   # chi(Q2(x,1)) by x
    g=chi[form(A3,B3,C3,one,allel)]      # chi(Q3(1,t)) by t
    tot=0
    # x=0: Q3(0,y)=C3 y^2
    tot+=int((chi2[0]*chi1*chi[form(A3,B3,C3,zero,allel)]).sum())
    # x!=0,y=0
    xs=allel[1:]; tot+=int((chi2[xs]*chi1[0]*chi[form(A3,B3,C3,xs,zero[1:])]).sum())
    # x,y !=0: sum_{i,j} a_i b_j c_{i+j}, x=g^i, t=g^j, y=g^{i+j}
    a=chi2[e].astype(float); b=g[e].astype(float); c=chi1[e].astype(float)
    # sum_i a_i sum_j b_j c_{i+j} = sum_i a_i (corr)_i ; corr_i = sum_j b_j c_{i+j}
    corr=np.fft.ifft(np.conj(np.fft.fft(b))*np.fft.fft(c)).real
    tot+=int(round((a*corr).sum()))
    # line z=0: points (x:1:0) and (1:0:0)
    z=chi[form(A1,B1,C1,one,zero)]*chi[form(A2,B2,C2,allel,zero)]*chi[form(A3,B3,C3,allel,one)]
    tot+=int(z.sum())
    tot+=int(chi[form(A1,B1,C1,zero[:1],zero[:1])][0]*chi[form(A2,B2,C2,one[:1],zero[:1])][0]*chi[form(A3,B3,C3,one[:1],zero[:1])][0])
    return tot
if __name__=="__main__":
    forms=[(25,26,13),(1,2,13),(9,26,13)]
    for p in map(int,sys.argv[1:]):
        print(p,[trace(p,k,forms) for k in (1,2,3)],flush=True)
