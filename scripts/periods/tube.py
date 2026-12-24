# Period module of X13 from tube cycles of the elliptic fibration over the x-line.
import mpmath as mp, sys, pickle
from itertools import permutations
mp.mp.dps=45
ap=(-13+1j*mp.sqrt(156))/25; am=(-13-1j*mp.sqrt(156))/25
sp=-1+2/mp.sqrt(13); sm=-1-2/mp.sqrt(13)
def c(x): return x*x+2*x+13
sing=[mp.mpc(0)]+[a/s for a in (ap,am) for s in (sp,sm)]+[mp.mpc(-1,2*mp.sqrt(3)),mp.mpc(-1,-2*mp.sqrt(3))]
def cands(x):
    rk=[mp.mpc(am),sp*x,sm*x]
    L=325*c(x)
    Lp=L
    for r in rk: Lp*=(ap-r)
    e=[-1/(ap-r) for r in rk]
    s=1/mp.sqrt(Lp); out=[]
    for (a,b,cc) in permutations(e):
        A=mp.sqrt(a-cc); B=mp.sqrt(a-b)
        for sa in (1,-1):
            M=mp.agm(sa*A,B)
            out.append(2*mp.pi/M*s)
    return out
def basis(x):
    G=cands(x); best=None
    for i in range(len(G)):
        for j in range(i+1,len(G)):
            ar=abs(mp.im(G[i]*mp.conj(G[j])))
            if ar>mp.mpf(10)**-30 and (best is None or ar<best[0]*(1-mp.mpf(10)**-20)): best=(ar,G[i],G[j])
    u,v=best[1],best[2]
    while True:
        if abs(v)<abs(u): u,v=v,u
        m=mp.nint(mp.re(v*mp.conj(u))/abs(u)**2)
        if m==0: break
        v-=m*u
    return u,v
def coords(z,u,v):
    det=mp.im(mp.conj(u)*v); return mp.im(mp.conj(z)*v)/det, mp.im(mp.conj(u)*z)/det
def track(A,B,x):
    u,v=basis(x)
    p1,q1=coords(A,u,v); p2,q2=coords(B,u,v)
    err=max(abs(p1-mp.nint(p1)),abs(q1-mp.nint(q1)),abs(p2-mp.nint(p2)),abs(q2-mp.nint(q2)))
    return mp.nint(p1)*u+mp.nint(q1)*v, mp.nint(p2)*u+mp.nint(q2)*v, err
X,W=None,None
import numpy as np
gx,gw=np.polynomial.legendre.leggauss(12)
GX=[mp.mpf(float(t)) for t in gx]; GW=[mp.mpf(float(w)) for w in gw]
def walk(A,B,pts):
    # walk along polyline pts (list of complex), tracking (A,B) and integrating A,B dx
    IA=mp.mpc(0); IB=mp.mpc(0); maxerr=0
    for k in range(len(pts)-1):
        x0,x1=pts[k],pts[k+1]; h=x1-x0
        A0,B0=A,B
        for t,w in zip(GX,GW):
            x=x0+(t+1)/2*h
            a,b,e=track(A0,B0,x); maxerr=max(maxerr,e)
            IA+=w*h/2*a; IB+=w*h/2*b
        A,B,e=track(A0,B0,x1); maxerr=max(maxerr,e)
    return A,B,IA,IB,maxerr
def polyline(z0,z1,h):
    n=max(2,int(abs(z1-z0)/h)+1); return [z0+(z1-z0)*k/n for k in range(n+1)]
def circle(s,start,m):
    r=start-s; return [s+r*mp.expj(2*mp.pi*k/m) for k in range(m+1)]
if __name__=="__main__":
    b=mp.mpc(sys.argv[1]) if len(sys.argv)>1 else mp.mpc(-2.0,0.13)
    A0,B0=basis(b)
    res=[]
    for i,s in enumerate(sing):
        others=[t for t in sing if t!=s]
        rho=0.3*min(abs(s-t) for t in others)
        dirn=(b-s)/abs(b-s); near=s+rho*dirn
        # check straight path clearance
        clear=min(min(abs(near+(b-near)*k/200-t) for k in range(201)) for t in others)
        path=polyline(b,near,0.02)+circle(s,near,240)[1:]+polyline(near,b,0.02)[1:]
        A,B,IA,IB,err=walk(A0,B0,path)
        M=[coords(A,A0,B0),coords(B,A0,B0)]
        Mi=[[int(mp.nint(M[0][0])),int(mp.nint(M[0][1]))],[int(mp.nint(M[1][0])),int(mp.nint(M[1][1]))]]
        dev=max(abs(M[r][cc]-Mi[r][cc]) for r in range(2) for cc in range(2))
        print(i,mp.nstr(s,8),'rho',mp.nstr(rho,4),'clear',mp.nstr(clear,4),'M',Mi,'dev',mp.nstr(dev,3),'trackerr',mp.nstr(err,3),flush=True)
        res.append((s,Mi,IA,IB))
    pickle.dump({'b':b,'A0':A0,'B0':B0,'res':res},open('tubes.pkl','wb'))
