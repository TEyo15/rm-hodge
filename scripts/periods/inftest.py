import mpmath as mp, pickle
from tube import *
d=pickle.load(open('tubes.pkl','rb')); b=d['b']; A0,B0=d['A0'],d['B0']
# walk along ray b -> b + R*dir, report |A|,|B| and shortest vector
dirn=mp.mpc(-1,-0.37); dirn/=abs(dirn)
A,B=A0,B0; x=b
for R in [1,2,4,8,16,32,64,128,256,512]:
    pts=polyline(x,b+R*dirn,0.02*max(1,abs(x)))
    A,B,IA,IB,err=walk(A,B,pts); x=b+R*dirn
    u,v=basis(x)
    print(R, mp.nstr(abs(A),6), mp.nstr(abs(B),6), 'short',mp.nstr(abs(u),6),'long',mp.nstr(abs(v),6),'err',mp.nstr(err,3),flush=True)
