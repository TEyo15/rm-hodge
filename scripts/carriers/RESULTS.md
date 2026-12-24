# Frobenius carriers on explicit K3 surfaces with real multiplication (22 Dec 2026)
Surface X13 (Elsenhans-Jahnel arXiv 1402.4555): w^2 = (25y^2+26yz+13z^2)(x^2+2xz+13z^2)(9x^2+26xy+13y^2), Picard 16, RM by Q(sqrt13) expected (d=2, m=3).
tr(F^k|T) = sum over P^2(F_{p^k}) of chi(f(P)) (count.py); char polys and factorisations (charpoly.py).
traces: 5 [5,25,125]; 7 [0,-14,0]; 11 [0,66,0]; 17 [-2,38,-24386]; 19 [0,-494,0]; 23 [-2,326,-45410]; 29 [-26,1430,3478]
Split primes 17, 23, 29: char poly = (x+p)^2 * quartic; quartic irreducible over Q, splits over Q(sqrt13) into conjugate quadratics. P with P(F)=sqrt13 on W-complement:
 17: P = -x^3/578 + 16x^2/289 - 29x/34 + 8    (P(-17)=47)
 23: P = -x^3/2116 + 11x^2/529 - 35x/92 + 11/2 (P(-23)=31)
 29: P = -x^3/8410 + 16x^2/4205 + 7x/290 + 8/5 (P(-29)=7)
Inert primes 7, 11, 19: a1=a3=0, F anticommutes with E; F^2 generates only an imaginary quadratic field on the W-complement: irregular.
p=5: all eigenvalues p times roots of unity (supersingular type): irregular.
Proven family X^(2,t) (RM by Q(sqrt2) proved in the paper), published quartics at 17, 23: split over Q(sqrt2);
 17: P = -x^3/2312 - 7x^2/578 - 21x/136 - 7/4 ; 23: P = -x^3/2116 - 13x^2/529 - 51x/92 - 13/2 ; P^2 = 2 mod quartic.

## i_p test (22 Dec): Frobenius bound on the E-block
f_p = [O_E : Z[pi, pibar] cap E] on the W-complement (glue with W and NS ignored); pi = Frobenius, pibar = p^2/pi = Verschiebung (transpose graph).
Script ip.py, counts fast2.py (FFT), table ip13.txt. Regular split primes up to 157 for X13:
 17:4 23:8 29:20 43:12 53:44 61:24 79:28 101:8 107:56 113:16 127:16 131:8 139:40 157:72   (gcd 4)
 103: split but char poly (x-103)^4 (x+103)^2: irregular.
 Z[pi] alone: index has p^2 at every p; adding pibar removes p entirely.
 f_p = 2c where t = b + c*sqrt13 is the E-trace of Frobenius on the W-complement; c is even at every prime tested.
sqrt2 family (published quartics): 17:8 23:4.
