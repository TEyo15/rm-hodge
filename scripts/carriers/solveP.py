import cypari2; pari=cypari2.Pari()
out=pari('''my(Y=Mod(y,y^2-13),h1=x^2+(-2*Y-16)*x+289,h2=x^2+(2*Y-16)*x+289,g=gcdext(h1,h2),u=g[1],v=g[2],P=Y*(v*h2-u*h1)); P=lift(P); h=x^4-32*x^3+782*x^2-9248*x+83521; [P, polcoef(P,0,y)==P, lift(Mod(P^2-13,h)), lift(Mod(P,h1*Mod(1,y^2-13))) ]''')
print(out)
