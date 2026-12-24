# Frobenius traces on T for K3 double planes w^2 = f(x,y,z), f a product of three
# quadratic forms (six lines). tr(F^k | T) = sum_{P in P^2(F_q)} chi(f(P)), q = p^k,
# valid when NS (rank 16: hyperplane + 15 nodes) is spanned by those classes.
import numpy as np, sys, itertools
def irreducible(p,k):
    # find monic irreducible poly of degree k over F_p with a primitive root x
    for coeffs in itertools.product(range(p), repeat=k):
        poly = list(coeffs)+[1]   # c0..c_{k-1},1
        if poly[0]==0: continue
        # build exp table of x
        q=p**k; e=[0]*(q-1); cur=[1]+[0]*(k-1); seen=set(); ok=True
        for i in range(q-1):
            code=sum(c*p**j for j,c in enumerate(cur)); 
            if code in seen: ok=False;break
            seen.add(code); e[i]=code
            # multiply by x
            nxt=[0]+cur[:-1]; top=cur[-1]
            cur=[(nxt[j]-top*poly[j])%p for j in range(k)]
        if ok and len(seen)==q-1: return e
    raise Exception
def tables(p,k):
    q=p**k; e=np.array(irreducible(p,k),dtype=np.int64)
    log=np.full(q,-1,dtype=np.int64); log[e]=np.arange(q-1)
    digits=np.array([[ (c//p**j)%p for j in range(k)] for c in range(q)],dtype=np.int64)
    pw=np.array([p**j for j in range(k)],dtype=np.int64)
    return q,e,log,digits,pw
def evalform(a,b,c,X,Y,T):
    # a X^2 + b XY + c Y^2 for element codes X,Y (broadcast), integers a,b,c
    q,e,log,digits,pw=T; p=None
    def mul(u,v):
        lu,lv=log[u],log[v]; r=e[(lu+lv)%(q-1)]
        return np.where((lu<0)|(lv<0),0,r)
    return mul,None
def run(p,k,forms):
    q,e,log,digits,pw=T=tables(p,k)
    def mul(u,v):
        lu,lv=log[u],log[v]; r=e[(lu+lv)%(q-1)]
        return np.where((lu<0)|(lv<0),0,r)
    def lin(terms):  # sum of c_i * u_i , c_i integers
        acc=0
        for c,u in terms: acc=acc+ (c%p)*digits[u]
        return ((acc%p)*pw).sum(-1)
    chi=np.where(log<0,0,np.where(log%2==0,1,-1))
    allel=np.arange(q)
    total=0
    # forms: list of (vars, a,b,c) meaning a*v1^2+b*v1*v2+c*v2^2 with vars among 'x','y','z'
    def val(form,x,y,z):
        (v1,v2),a,b,c=form; d={'x':x,'y':y,'z':z}; u,v=d[v1],d[v2]
        return lin([(a,mul(u,u)),(b,mul(u,v)),(c,mul(v,v))])
    one=np.ones(1,dtype=np.int64)  # code 1 = element 1
    # affine z=1: x,y over F_q (chunk over x)
    zc=np.full((1,1),1,dtype=np.int64)
    for i0 in range(0,q,256):
        x=allel[i0:i0+256][:,None]; y=allel[None,:]
        s=np.ones((x.shape[0],q),dtype=np.int64)
        for f in forms: s=s*chi[val(f,np.broadcast_to(x,s.shape),np.broadcast_to(y,s.shape),np.broadcast_to(zc,s.shape))]
        total+=int(s.sum())
    # z=0, y=1: (x:1:0)
    x=allel; s=np.ones(q,dtype=np.int64)
    for f in forms: s=s*chi[val(f,x,np.ones(q,dtype=np.int64),np.zeros(q,dtype=np.int64))]
    total+=int(s.sum())
    # (1:0:0)
    s=1
    for f in forms: s*=int(chi[val(f,np.array([1]),np.array([0]),np.array([0]))][0])
    total+=s
    return total
if __name__=="__main__":
    p=int(sys.argv[1]); K=int(sys.argv[2])
    forms=[(('y','z'),25,26,13),(('x','z'),1,2,13),(('x','y'),9,26,13)]
    print(p,[run(p,k,forms) for k in range(1,K+1)],flush=True)
