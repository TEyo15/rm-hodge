import mpmath as mp
mp.mp.dps=40
from itertools import permutations
def cubic_lattice_gens(e):
    # candidate periods of dt/sqrt((t-e1)(t-e2)(t-e3)) via complex AGM
    out=[]
    for (a,b,c) in permutations(e):
        A=mp.sqrt(a-c); B=mp.sqrt(a-b)
        for sa in (1,-1):
            for sb in (1,-1):
                M=mp.agm(sa*A,sb*B)
                if abs(M)>0: out.append(2*mp.pi/M)
    return out
def seg_quad(e,i,j):
    # 2*int_{ei}^{ej} dt/sqrt(f) along straight segment with continuous branch
    ei,ej=e[i],e[j]; k=[m for m in range(3) if m not in (i,j)][0]; ek=e[k]
    d=ej-ei; b=ei-ek
    f=lambda th: 1/(mp.sqrt(b)*mp.sqrt((ei+(1-mp.cos(th))/2*d-ek)/b))
    return 2*mp.quad(f,[0,mp.pi])/(1j)
if __name__=="__main__":
    e=[mp.mpc(0),mp.mpc(1.3,0.4),mp.mpc(-0.7,1.1)]
    G=cubic_lattice_gens(e)
    q=[seg_quad(e,i,j) for (i,j) in [(0,1),(0,2),(1,2)]]
    print('quad',[mp.nstr(t,15) for t in q])
    # check: express q's in terms of two AGM values with max area
    best=None
    for a in G:
        for b in G:
            ar=abs(mp.im(a*mp.conj(b)))
            if ar>1e-10 and (best is None or ar<best[0]): best=(ar,a,b)
    u,v=best[1],best[2]
    for z in q+G:
        det=mp.im(mp.conj(u)*v); p=mp.im(mp.conj(z)*v)/det; qq=mp.im(mp.conj(u)*z)/det
        print(mp.nstr(p,12),mp.nstr(qq,12))
