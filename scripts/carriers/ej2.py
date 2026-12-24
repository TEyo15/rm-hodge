import cypari2; pari=cypari2.Pari()
for p,h in [(17,'x^4+28*x^3+646*x^2+8092*x+83521'),(23,'x^4+52*x^3+1702*x^2+27508*x+279841')]:
    print(p, pari('factor(%s)'%h), pari('nffactor(nfinit(y^2-2),%s)'%h))
    print(pari('''my(f=nffactor(nfinit(y^2-2),%s)[,1],Y=Mod(y,y^2-2),h1=subst(lift(f[1]),y,Y),h2=subst(lift(f[2]),y,Y),g=gcdext(h1,h2),P=lift(Y*(g[2]*h2-g[1]*h1))); [P, lift(Mod(P^2-2,%s))]'''%(h,h)))
