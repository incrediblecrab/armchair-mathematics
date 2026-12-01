REPORT:

**No counterexample occurs in the theta-pencil family.** For each of the four sign pairs and every integer width \(m\ge2\), the dual Chow polynomial has eight distinct, strictly negative roots. All 12 specified finite follow-ons also have only simple negative roots. This excludes the proposed family as a source of counterexamples; it does not settle Conjecture 7.3.

**Exact pencil certificate.** Direct inversion of the sign-twisted reversed characteristic kernel gives the coefficients below, in ascending order through \(x^4\). The remaining four coefficients follow by reciprocity. In the inversion, the coefficient of \(x^i\) in \(\chi^{\rm rev}_{FK}\) was computed by summing \((-1)^{|A|}\) over \(A\subseteq K\setminus F\) with \(\operatorname{rk}(F\cup A)-\operatorname{rk}(F)=i\); grouping by closure gives precisely the defining Möbius sum.

| \((\sigma,\tau)\) | \(H_2\), coefficients 0–4 | \(H_3\), coefficients 0–4 |
|---|---|---|
| \(++\) | 36, 11497, 269440, 1461494, 2502775 | 54, 16417, 376386, 2019229, 3446072 |
| \(+-\) | 44, 14655, 346537, 1883082, 3225510 | 66, 21151, 491741, 2649041, 4525157 |
| \(-+\) | 46, 15355, 361663, 1961592, 3358135 | 69, 22195, 514076, 2764357, 4719623 |
| \(--\) | 48, 16209, 381558, 2067542, 3538252 | 72, 23474, 543748, 2921903, 4987197 |

These two widths determine every width. Fix a flat \(F\) of the old columns, including the anchor among the old ground elements. A flat with old trace \(F\) can contain no pencil column; its nonempty alternatives are exactly **one chosen column** if \(e_u\notin\operatorname{span}F\), or **all columns** if \(e_u\in\operatorname{span}F\). Indeed, each pencil column introduces the new \(z\)-coordinate, and the difference of any two is a nonzero multiple of \(e_u\). Thus in any flag, all singleton choices must carry the same label. Every unlabeled flag pattern has either one realization or \(m\) realizations, with ranks independent of \(m\). The flag formula (Theorem 4.9) therefore gives \(H_m=H_2+(m-2)(H_3-H_2)\).

For **both** \(H_2\) and \(H_3-H_2\), in **all four** rows, exact evaluation gives
\[
\begin{array}{c|ccccc}
x&0&-1/64&-1/8&-1/2&-1\\ \hline
\operatorname{sign}&+&-&+&-&+
\end{array}
\]
Hence \(H_m\) has a root in each of four disjoint intervals in \((-1,0)\), and reciprocity gives four more below \(-1\). This exhausts degree eight for every \(m\ge2\). Independently, the leading-coefficient and discriminant factors had no zeros on \([2,\infty)\), and each width-two Sturm sequence had variations \((8,0,0)\) at \((-\infty,0,+\infty)\).

**Finite follow-ons.** Exact computation on the flat lattices using Propositions 4.6–4.7 gave the following Sturm results for \(H/\gcd(H,H')\). In each row the squarefree degree equals the full degree, and the variation drop occurs entirely below zero.

| Construction | Parameters tested | Squarefree degree | \(V(-\infty),V(0),V(+\infty)\) |
|---|---|---:|---|
| \((2,3,5)\), both terminals anchored | All four sign pairs | 8 | \((8,0,0)\) |
| \((2,3,2,4)\), all vertices anchored | All four sign pairs | 8 | \((8,0,0)\) |
| \((2,3,4,4)\), both signs on every fourth-path edge | \((s,t)\in\{1,2\}\times\{1,3\}\) | 10 | \((10,0,0)\) |
