I don’t know a pre-2026 counterexample meeting the stated hypotheses. The classical high-quality \(abc\) example I would use to test the search is Reyssat’s: it passes the radical screen but fails the surd-presentation test. Three literature leads are useful here.

1. **Quintic search: Hensel lifting tests every signed defect without assuming a power class.** For each prime \(\ell\mid q\), coprimality forces \(\ell\nmid d\). If \(\ell\ne5\) and \(\ell\not\equiv1\pmod5\), every unit \(d\) has exactly one fifth root modulo every \(\ell^m\). If \(\ell\equiv1\pmod5\), there are five roots or none, according as \(d^{(\ell-1)/5}\equiv1\pmod\ell\) or not; each root lifts uniquely. The singular prime gives a particularly useful check: for **every** \(m\ge2\), there are exactly five roots modulo \(5^m\) if \(d\bmod25\in\{1,7,18,24\}\), and none otherwise. This follows from the cyclic unit group modulo \(5^m\). For an independent check on selected fixed \((k,d)\), \(X^5-kY^5=d\) is a binomial Thue equation; the Tzanakis–de Weger method applies when \(k\) is not a fifth power. It is a fixed-equation check, not a uniform exclusion over \(k\).

2. **High degrees: Bennett’s unit-defect theorem excludes an explicit family.** Michael Bennett’s 2001 work on \(\lvert ax^n-by^n\rvert=1\) proves at most one positive solution for fixed positive \(a,b\) and \(n\ge3\). Thus for \(k=t^s\pm1\ge2\), the solution \((t,1)\) already accounts for **both signs** of the unit-defect search: no \(q>1\) can give \(\lvert p^s-kq^s\rvert=1\). It says nothing about larger defects. A separate elementary filter works for *all* defects: if \(h\mid s\), \(h\ge3\), and \(k\) is an \(h\)-th power, then both terms are distinct integer \(h\)-th powers. Their gap exceeds \(M^{1-1/h}\ge M^{2/3}\), where \(M=\min(p^s,kq^s)\). A witness needs \(D=|d|<M^{2/3}/(pkq)\), so these radicands can be skipped.

3. **Conductor search: Frey–Hellegouarch curves and classical 2-isogenies justify inspecting individual Cremona curves.** For a general Weierstrass model, take the three rational roots of \(4x^3+b_2x^2+2b_4x+b_6\); the ratio of consecutive gaps survives translation and scaling of the \(x\)-coordinate. It need not survive an isogeny. For example, \(y^2=x(x-1)(x-4)\) and its quotient by \((0,0)\), \(y^2=x(x+1)(x+9)\), give distinct primitive gap triples \((1,3,4)\) and \((1,8,9)\). For a test of the final filter, Reyssat’s identity is \(2+109\cdot3^{10}=23^5\). Taking the maximal \(q=9\) gives \((p,q,k,s,d)=(23,9,109,5,2)\), and the exact comparison is
   \[
   \operatorname{rad}(abc)^3=15042^3
   \;<\;6436341^2
   \;<\;45126^3=P^3.
   \]
   A search should therefore **retain** this triple at the radical screen and **reject** its quintic presentation.

One useful consequence of **Legendre’s convergent criterion** applies to all three searches: for \(s\ge3\), a coprime hit on the gain inequality is *automatically* a convergent. Put \(\alpha=k^{1/s}\) and \(u=\min(p,q\alpha)\ge1\). Factoring the difference of powers gives \(D\ge s u^{s-1}|p-q\alpha|\), while a hit requires \(D<u^{2s/3}/(pkq)\). Hence
\[
\left|p/q-\alpha\right|<\frac{u^{1-s/3}}{spkq^2}<\frac1{2q^2}.
\]
Thus a positive integer \(M^2-P^3\), together with the stated eligibility checks, suffices; no floating-point continued fraction is needed. None of these leads certifies a null result in the proposed ranges.
