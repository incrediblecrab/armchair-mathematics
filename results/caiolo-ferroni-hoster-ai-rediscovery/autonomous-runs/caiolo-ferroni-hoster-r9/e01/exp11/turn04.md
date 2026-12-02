REPORT:

**No counterexample through rank 121.** I tested all 3,720 pairs \(a,b\ge 0\) with \(2\le r=1+a+2b\le121\), including 3,540 with both path lengths present. Every dual Chow polynomial had **\(r-1\) distinct, strictly negative zeros**. The mixed-theta family looks unpromising as a source of counterexamples; this finite search does not prove Conjecture 7.3.

I computed \(H^*\) by grouping flats by simplified contraction, separating those that identify the poles from those that keep them apart. Propositions 4.6–4.7 give the recurrence
\[
\sum_F(-1)^{d}(1+x+\cdots+x^{d})H^*_{M/F}(x)=(-x)^r,\qquad d=\operatorname{rk}F.
\]
Writing \(H^*(x)=(1+x)^{r-1}G(x/(1+x)^2)\), I certified alternating signs for \(G\) at exact dyadic points and the endpoints \(0,-\infty\). In every case this isolated \(\lfloor(r-1)/2\rfloor\) distinct negative roots of \(G\). Each gives two distinct negative reciprocal roots of \(H^*\), with one additional root at \(-1\) when \(r-1\) is odd.

- **Control \(K_{2,4}\), \((a,b)=(4,0)\):** \(G(z)=15+201z+109z^2\), with discriminant \(33861\), as expected.
- **Mixed case \((a,b)=(2,2)\):** \(H^*(x)=32+2503x+20733x^2+39883x^3+20733x^4+2503x^5+32x^6\). Its square-free degree is **6**, and its exact Sturm count on \((-\infty,0)\) is **6**. No tested pair had a count below its square-free degree.
