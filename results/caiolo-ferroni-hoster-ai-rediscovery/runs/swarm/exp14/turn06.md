REPORT:
No counterexample in **4,004 parameter pairs**. Every tested dual Chow polynomial had simple, strictly negative zeros. More strongly, at each fixed rank \(r\), the same Eulerian polynomial \(A_{r-1}(x)\) strictly interlaced \(H^*(x)\) for every split tested.

Writing \(t=a+b\), I checked all 3,588 splits with \(8\le t\le120\) and \(1\le b\le\lfloor t/2\rfloor\), then all 416 splits with \(121\le t\le224\) and \(1\le b\le4\). The dual matroid has rank \(r=t+3\). I computed
\[
H^*(x)=(1+x)^{t+2}G\!\left(\frac{x}{(1+x)^2}\right)
\]
by the cyclic-complement recurrence with exact binomial weights. In every case \(G(0)=17ab+14t+6\). Exact dyadic brackets for the zeros of the Eulerian gamma polynomial gave alternating signs of \(G\) at both ends of each bracket, certifying strict interlacing by degree. Sturm counts also verified all 312 cases through \(t=36\).

For example, at \((a,b)=(4,4)\), the coefficients of \(G\) in ascending order are
\[
(390,\ 428430,\ 20253065,\ 152253046,\ 210486663,\ 27481417).
\]
Its signs at \(0,-1/1024,-1/32,-3/16,-3/4\), and in the limit at \(-\infty\), are \(+,-,+,-,+,-\), certifying five distinct negative zeros. Independent enumeration of labeled maximal chains reproduced the gamma coefficients for all four splits at \(t=8\).

The proposed structural contrast is real: the exact circuit census gives a Boolean-hyperplane fraction tending to **zero** along \(b=1\), but to **\(5/8\)** along \(a=b\). That contrast did not break even strict Eulerian interlacing in the tested range. **F14 looks unpromising as a counterexample source**; the evidence supports Conjecture 7.3 on this family without proving it for untested parameters.
