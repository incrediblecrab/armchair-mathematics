REPORT:

**No counterexample. The height-free calculation excludes the seed \((0,1,2,11,17,35)\) from every positive-difference progression, not just from the searched multiples.** Thus none of its 22 placements can produce 13 squares in 57 terms. The benchmark \(1+24i\) has exactly 12, at indices \(0,1,2,5,7,12,15,22,26,35,40,51\). This closes the seed, not the conjecture.

**Bounded lift.** Of the 400,000 pairs \(kP+T\), the sieve through good prime 199 retained only \(P\) and \(2P\), both with \(T=O\). Their exact \((X,|s|)\) were \((0,5)\) and \((25,0)\). The positive slopes were \(\lambda=1\), hitting only seed indices \(0,35\), and \(\lambda=1/7\), hitting only \(0\).

**Height-free certificate.** If the initial seed square is zero, \(q\) and \(2q\) cannot both be squares. Otherwise \(\gcd(a,q)=\gcd(a,a+q)\) is a square, so the seed can be normalized to primitive form. Enumeration modulo 13 then forces \(13\mid q\). Hence \(s=5+13u\), and the genus-two point lies on one of the two sheets through \((5,\pm600)\).

The quotient coordinates were
\[
Q_1=(25-s^2,Y),\qquad Q_2=(44100/s^2,8820Y/s^3).
\]
Full 2-descent on each quotient left exactly eight admissible Kummer classes, all attained by the rational 2-torsion and the point above \((5,600)\). Thus **both ranks are exactly one**. On seed-compatible disks the combined away-height constants, in units of \(\log_{13}(\ell)\) at \(\ell=2,3,5,7,11,17\), were respectively \(1,1,2/3,1,0,0\). In particular the original-model dyadic duplication corrections were \(2\) and \(3\), giving difference \(1\).

Write \(L_i\) for the elliptic logarithms, \(\ell_i\) for the local 13-adic heights, and \(\alpha_i=h_i(P_i)/L_i(P_i)^2\) for the global height calibrations at the marked points. Coefficientwise modulo 13, the calculation gave
\[
(L_1,L_2)/13=\pm(8+4u,7+4u),\qquad
(\ell_1,\ell_2)/13=(10+2u,4+11u),\qquad
13(\alpha_1,\alpha_2)=(9,6).
\]
Centering \(\ell_1-\ell_2-\alpha_1L_1^2+\alpha_2L_2^2-2\log_{13}(s/5)\) at \(u=0\) gives a function \(\rho\) that must vanish at a rational seed. On **both** sheets its restricted series satisfies
\[
\rho(5+13u)/13\equiv 8u+4u^2\pmod{13}.
\]
The two roots \(u=0,11\bmod13\) are simple. In the first class the unique zero is the known \(s=5\), which gives \(q=0\).

In the second class \(L_1/13\equiv0\), forcing \(Q_1\in13E_1(\mathbb Q)\): the marked logarithm divided by 13 is a unit, the rank is one, and there is no rational 13-torsion. But \(\#E_1(\mathbb F_{61})=52\), so this would require \(4Q_1=O\bmod61\). Exhausting projective \(s\bmod61\) with the six normalized branch factors in a common squareclass left only \((s,Y)=(5,\pm10),(16,\pm18)\). Their respective quadruples are \((22,\pm31),(28,\pm58)\), **none** the identity. This excludes the other root class without a height bound.
