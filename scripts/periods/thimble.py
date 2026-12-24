import mpmath as mp, pickle
from tube import *
d=pickle.load(open('tubes.pkl','rb')); b=d['b']; A0,B0=d['A0'],d['B0']
gx20,gw20=np.polynomial.legendre.leggauss(30)
G20=[mp.mpf(float(t)) for t in gx20]; W20=[mp.mpf(float(w)) for w in gw20]
def last_panel(A,B,x0,xe,mode):
    # integrate from x0 to xe; mode 'lin' (analytic) or 'sqrt' (integrand ~ (x-xe)^(-1/2))
    nodes=[]
    for t,w in zip(G20,W20):
        s=(t+1)/2   # in (0,1)
        if mode=='lin':
            x=x0+(xe-x0)*s; jac=(xe-x0)/2*w
        else:
            # x = xe + (x0-xe)*(1-s)^2 ; dx = -2(x0-xe)(1-s) ds
            x=xe+(x0-xe)*(1-s)**2; jac=-2*(x0-xe)*(1-s)*w/2
        nodes.append((abs(x-x0),x,jac))
    nodes.sort(key=lambda z:z[0])
    IA=mp.mpc(0); IB=mp.mpc(0); a,bb=A,B; xprev=x0; maxerr=0
    for _,x,jac in nodes:
        # small steps from xprev to x for safe tracking
        for y in polyline(xprev,x,abs(x-xe)/3+mp.mpf(10)**-30)[1:]:
            a,bb,e=track(a,bb,y); maxerr=max(maxerr,e)
        IA+=jac*a; IB+=jac*bb; xprev=x
    return IA,IB,a,bb,xprev,maxerr
out={}
for i,s in enumerate(sing):
    others=[t for t in sing if t!=s]
    rho=0.3*min(abs(s-t) for t in others)
    dirn=(b-s)/abs(b-s); near=s+rho*dirn
    A,B,IA,IB,err=walk(A0,B0,polyline(b,near,0.02))
    mode='sqrt' if i>=5 else 'lin'
    jA,jB,a,bb,xl,err2=last_panel(A,B,near,s,mode)
    IA+=jA; IB+=jB
    # vanishing cycle: shortest vector at the last node, in coordinates of tracked (a,bb)
    u,v=basis(xl); p,q=coords(u,a,bb)
    print(i,'mode',mode,'short vec coords',mp.nstr(p,6),mp.nstr(q,6),'|short|',mp.nstr(abs(u),6),'|long|',mp.nstr(abs(v),6),'err',mp.nstr(max(err,err2),3),flush=True)
    out[i]=(s,mode,IA,IB,(int(mp.nint(p)),int(mp.nint(q))))
# infinity along ray
dirn=mp.mpc(-1,-0.37); dirn/=abs(dirn); X0=b+4*dirn
A,B,IA,IB,err=walk(A0,B0,polyline(b,X0,0.02))
# u = 1/x from u0=1/X0 to 0 ; x=1/u, dx=-du/u^2
u0=1/X0; nodes=[]
for t,w in zip(G20,W20):
    s=(t+1)/2; uu=u0*(1-s); jac=-u0*w/2
    nodes.append((s,uu,jac))
a,bb=A,B; xprev=X0; jA=mp.mpc(0); jB=mp.mpc(0); err2=0
for s,uu,jac in nodes:
    x=1/uu
    # track along ray in geometric steps
    r0=abs(xprev); r1=abs(x); k=int(mp.log(r1/r0)/mp.log(1.03))+2
    for j in range(1,k+1):
        y=xprev*(x/xprev)**(mp.mpf(j)/k)
        a,bb,e=track(a,bb,y); err2=max(err2,e)
    jA+=jac*a*(-1/uu**2); jB+=jac*bb*(-1/uu**2); xprev=x
IA+=jA; IB+=jB
u,v=basis(xprev); p,q=coords(u,a,bb)
print('inf short vec coords',mp.nstr(p,6),mp.nstr(q,6),'|short|',mp.nstr(abs(u),6),'err',mp.nstr(max(err,err2),3))
out['inf']=(None,'lin',IA,IB,(int(mp.nint(p)),int(mp.nint(q))))
pickle.dump(out,open('thimbles.pkl','wb'))
