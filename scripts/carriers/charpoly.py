import cypari2; pari=cypari2.Pari()
def cp(p,s,eps):
    s1,s2,s3=s
    e1=s1; e2=(e1*s1-s2)//2; e3=(e2*s1-e1*s2+s3)//3
    assert (e1*s1-s2)%2==0 and (e2*s1-e1*s2+s3)%3==0
    e=[1,e1,e2,e3,eps*p**2*e2,eps*p**4*e1,eps*p**6]
    # det(1 - tF) = sum (-1)^i e_i t^i ; we want char poly of F: x^6 - e1 x^5 + e2 x^4 - ...
    return pari('Pol(%s)'%str([(-1)**i*e[i] for i in range(7)]))
import sys
for line in open('traces.txt'):
    p,rest=line.split(' ',1); p=int(p); s=eval(rest)
    for eps in (1,-1):
        try: P=cp(p,s,eps)
        except AssertionError: print(p,eps,'non-integral');continue
        if eps==-1 and (s[0]*s[0]) and False: pass
        f=pari.factor(P)
        nf=pari.nfinit('y^2-13')
        g=pari.nffactor(nf,P)
        print(p,eps,'charpoly',P,'\n  over Q:',f,'\n  over Q(sqrt13):',g)
