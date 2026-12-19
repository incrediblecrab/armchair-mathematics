I don’t know a published counterexample meeting the coprimality and gain conditions. The strongest useful technique here is **nearest bounded-denominator rational reconstruction**: it tests the entire proposed quintic band with one candidate per radicand, without needing prior exclusions for small \(k\).

1. **Quintics — use the closest fraction, not the least-denominator fraction in the dyadic interval.** This is the classical continued-fraction/Farey approximation problem. Put \(Q=10^{10}\), \(B=2^{70}\), and \(x=\lfloor Bk^{1/5}\rfloor/B\). For any winning \(p/q\) in the band, the stated error bound gives
   \[
   q|x-p/q|<\frac{Q}{B}+\frac{1}{kq p^{5/3}}<\frac{1}{2Q},
   \]
   using \(p>q>10^5\) and \(k\ge2\). Every other reduced \(r/t\) with \(t\le Q\) is at least \(1/(qQ)\) from \(p/q\), so it is **strictly farther from \(x\)**. Thus the unique closest fraction to the exact rational \(x\), among denominators at most \(Q\), must be the witness if one exists. Compute it by continued fractions and apply the exact gain test. Unlike the interval proposal, this does not require the witness itself to lie within \(2^{-70}\) of the root.

2. **Degrees 7 and 9 — modular lifting for all defects; binomial Thue theory for unit defects.** The proposed digit step is classical Hensel lifting in linear-congruence form. With \(h=\gcd(s,q)\), a unit residue \(r\) lifts precisely when \(h\mid(d-r^s)/q\); in that case there are exactly \(h\) classes of \(u\bmod q\) before the range and full-divisibility tests. For \(d=\pm1\) there is a further sieve: if \(\gcd(s,\varphi(q^s))=1\), the \(s\)-power map on units is bijective, so \(p\equiv\pm1\bmod q^s\), impossible for \(q<p<q^2\). A separate literature exclusion is Michael Bennett’s 2001 result on \(\lvert ax^n-by^n\rvert=1\): for fixed positive \(a,b\) and \(n\ge3\) there is at most one positive solution. Hence **\(k=H^s\pm1\) cannot give a unit-defect witness with \(q>1\)**: \((H,1)\) already supplies the solution. Neither sieve discards any \(|d|>1\) case.

3. **Composite degrees — factor differences of powers before searching for perfect powers in convergents.** If \(k=H^e\) for some \(e\mid s\), \(e\ge3\), set \(x=p^{s/e}\), \(y=Hq^{s/e}\). Irrationality gives \(x\ne y\), so elementary factorization yields
   \[
   D=|x^e-y^e|\ge x^{e-1}\ge p^{2s/3}.
   \]
   But a win requires \(D<p^{2s/3-1}/(kq)\). This excludes, for example, **every cubic radicand \(k=H^3\) in degrees 9 and \(6m\)**, even when the auxiliary root is not an integer. For surviving auxiliary convergents \(X/Y\), classical exact perfect-power detection applies: since \(\gcd(X,Y)=1\), both are \(m\)th powers exactly when \(XY\) is. For a fixed convergent it suffices to test the **largest admissible such \(m\)** for existence: \(D=|X^t-kY^t|\) and \(M=\min(X^t,kY^t)\) stay fixed, while \(P=Dk(XY)^{1/m}\) strictly decreases.

These are candidate reductions and exact family exclusions, not a completed search. None supplies a positive \(M^2-P^3\) certificate or establishes the proposed \(c>10^{31}\) cutoff.
