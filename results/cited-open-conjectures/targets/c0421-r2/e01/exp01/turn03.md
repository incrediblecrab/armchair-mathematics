REPORT:

**No counterexample was found. The three highest indices cannot cover all nonresidues for any prime \(p\equiv1\pmod4\).** An exact differential identity gives a lower bound: for \(p\ge13\), those three rows miss at least \(\lceil(p-9)/20\rceil\) nonresidues. This rules out the proposed mechanism, not a cover using all rows.

I tested all 329 primes \(p\equiv1\pmod4\) through 5000. In every case, \(2\deg\gcd(Y^n+1,Q_n)=h(-4p)\), with \(n=(p-1)/2\) and the class number computed by reduced forms. The preceding two rows together hit **at most four** nonresidues. Of 383,260 nonresidues across the tested primes, 377,137 survived the top three rows and 220,322 survived **all** rows; every prime had a survivor. For example, at \(p=4993\) the top three hit counts were \((1,0,16)\), and 1393 nonresidues survived all rows. The least was \(c=10\), with exact certificate
\[
10^{2496}\equiv-1,\qquad \prod_{r=0}^{2496}Q_r(10)\equiv2260\pmod{4993}.
\]

**Certificate for the uniform obstruction.** Put \(y=P_n(x)\), \(v=P_{n-1}(x)\), and \(T=2(1-x^2)d/dx\). The Legendre identities give \(Ty=xy-v\), \(Tv=y-xv\), and \(3P_{n-2}=4xv-y\) modulo \(p\). Thus the product to test is \(G=yv(4xv-y)\).

The symbolic computation is reproducible with a \(5\times4\) matrix: take row \(k\) to be the coefficients of \(T^kG\) in \((y^3,y^2v,yv^2,v^3)\), for \(0\le k\le4\), using the two derivative rules above. Its alternating maximal minors, divided by their common factor and normalized to \(A_4=576x^4-256x^2-77\), give \(L=\sum A_kT^k\) with \(L(G)=0\). The exact degree and leading-coefficient calculations are
\[
\max_k(\deg A_k+k)=8,\qquad
[x^{m+8}]L(x^m)=I(m)=576(2m-3)^2(2m+1)(2m+9).
\]

Now let \(t\) be the number of nonresidues missed by the three rows. The rational function \(R=G/(1+x^{p-1})\) has exactly \(2t\) simple poles: each missed \(c\) contributes the two roots of \(x^2=c\). At infinity \(R\) has leading exponent \(n-3\), and \(I(n-3)\equiv-691200\not\equiv0\pmod p\) for \(p\equiv1\pmod4,\ p\ge13\). Hence \(L(R)\ne0\) and has a pole of order \(n+5\) at infinity. Its finite poles have order at most five each.

On the other hand, \(G=R+x^p(R/x)\). Since \(T(x^p)=0\) and \(R/x\) is regular at zero, \(L(R)=-x^pL(R/x)\) has a zero of order at least \(p\) there. Comparing this with the total pole order gives \(p\le n+5+10t\), proving the bound. At the remaining prime \(p=5\), \(c=3\) survives with \((Q_0,Q_1,Q_2)(3)=(1,1,4)\pmod5\).

The full-row computations therefore favor Conjecture 1.7 in the tested family, without proving it.
