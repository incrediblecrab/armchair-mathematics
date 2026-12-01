REPORT:

**F3 is ruled out for the entire parameter family.** Every admissible \((p,k,h)\) gives a dual Chow polynomial with five distinct negative real zeros. This supports Conjecture 7.3 for these spikes, not for matroids in general.

Let \(e_j\) be the \(j\)-th elementary symmetric function of the leg lengths \((p,p,p,p,k,k)\), and let \(B=hp^2k^2\). Counting thin and thick flags, applying Theorem 4.9, and accounting for the \(B\) closed transversals gives the exact polynomial
\[
H^*(x)=(1+x)^5\Gamma\!\left(\frac{x}{(1+x)^2}\right),
\qquad \Gamma(t)=a+bt+ct^2,
\]
where
\[
\begin{aligned}
a&=e_5-5-B,\\
b&=26e_5+2e_3+3e_2+4e_1-89-52B,\\
c&=43e_5+8e_3+3e_2+16e_1+14-136B.
\end{aligned}
\]

**Exact certificate:** \(-1/8\) separates the two zeros of \(\Gamma\) for every admissible parameter. Indeed,
\[
e_5=2p^4k+4p^3k^2\ge 6p^3k^2\ge 6B.
\]
Since \(e_5\ge192\), this gives \(a,c>0\) and
\[
-64\Gamma(-1/8)
=101e_5+8e_3+21e_2+16e_1-406-216B
\ge65e_5-406>0.
\]
Thus one gamma zero lies below \(-1/8\) and the other between \(-1/8\) and \(0\). Each negative gamma zero \(t\) yields two distinct negative reciprocal solutions of \(x/(1+x)^2=t\); the fifth zero is \(-1\).

The exact sweep over admissible primes \(p\le1000\) covered 39,408 pairs \((p,k)\), representing 25,746,552 triples. For every pair the gamma discriminant was smallest at \(h=p\). Its least observed value was \(80{,}716{,}959{,}769\), at \((p,k,h)=(7,2,7)\), with \((a,b,c)=(13{,}715,327{,}637,485{,}400)\).
