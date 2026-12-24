# Frobenius bound on the E-block of i_p.  R_p = Z[pi, pibar] (Frobenius and Verschiebung graphs)
# acting on the W-complement (rank 4); f_p = [O_E : R_p cap E] is an upper bound for the E-block
# index at p coming from Frobenius cycles alone (glue with W and NS ignored).
import cypari2, sys
from math import gcd
pari=cypari2.Pari()
def analyse(p,s,D):
    s1,s2,s3=s; e1=s1; e2=(e1*s1-s2)//2; e3=(e2*s1-e1*s2+s3)//3
    if e3==0: return None,'e3=0'
    P=pari('Pol(%s)'%[1,-e1,e2,-e3,p**2*e2,-p**4*e1,p**6])
    f=pari.nffactor(pari.nfinit('y^2-%d'%D),P)
    quads=[f[0][i] for i in range(len(f[0])) if pari.poldegree(f[0][i])==2]
    lins=[(f[0][i],f[1][i]) for i in range(len(f[0])) if pari.poldegree(f[0][i])==1]
    if len(quads)!=2: return None,'no split: %s'%pari.factor(P)
    pari('Y=Mod(y,y^2-%d); h1=subst(lift(%s),y,Y); h2=subst(lift(%s),y,Y); h=simplify(lift(h1*h2)); g=gcdext(h1,h2); Pp=simplify(lift(Y*(g[2]*h2-g[1]*h1)));'%(D,quads[0],quads[1]))
    pari('V(r)=my(t=lift(Mod(r,h)));vector(4,i,polcoef(t,i-1))~')
    pari('ib=%d/Mod(x,h); B=matconcat([V(1),V(x),V(x^2),V(x^3),V(ib),V(ib^2),V(ib^3)]); d0=lcm(apply(denominator,concat(Vec(B)))); B=mathnf(B*d0)/d0;'%(p*p))
    w='(1+Pp)/2' if D%4==1 else 'Pp'
    f_p=int(pari('C=matsolve(B,matconcat([V(1),V(%s)])); d=lcm(apply(denominator,concat(Vec(C)))); d^4/matdet(mathnf(matconcat([C*d,d*matid(4)])))'%w))
    # also index of Z[pi] alone
    fz=int(pari('B0=matconcat([V(1),V(x),V(x^2),V(x^3)]); Cz=matsolve(B0,matconcat([V(1),V(%s)])); dz=lcm(apply(denominator,concat(Vec(Cz)))); dz^4/matdet(mathnf(matconcat([Cz*dz,dz*matid(4)])))'%w))
    OL=int(pari('ZK=nfbasis(h); MK=matconcat(vector(4,i,V(ZK[i]))); abs(matdet(B)/matdet(MK))'))
    global LAST_OL; LAST_OL=OL
    return (p, [str(l) for l in lins], f_p, pari.factor(f_p) if f_p>1 else 1, fz, pari.factor(fz) if fz>1 else 1, str(pari('h'))), 'ok'
if __name__=="__main__":
    D=int(sys.argv[2])
    for line in open(sys.argv[1]):
        p,rest=line.split(' ',1); r,msg=analyse(int(p),eval(rest),D)
        if r: print('p=%d  W-factor %s  f_p(Z[pi,pibar])=%s %s   f_p(Z[pi])=%s %s   [O_L:Z[pi,pibar]]=%s   h=%s'%(r[0],r[1],r[2],r[3],r[4],r[5],LAST_OL,r[6]))
        else: print('p=%s %s'%(p,msg))
