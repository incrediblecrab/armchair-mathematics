REPORT:

**No counterexample occurs in the specified range.** All 20 triples \(1\le u\le v\le w\le4\) passed for both the non-Pappus expansion dual and its Pappus control. In every case, with \(r=3+u+v+w\), the dual Chow polynomial \(H^*\) has **\(r-1\) distinct, strictly negative zeros**.

The certificate is a direct Sturm count on \(H^*\), not an inference from Newton inequalities. I enumerated flats by the single-increment rank test and computed \(H^*=(W^{-1}A)_{\hat0\hat1}\), using \(W_{st}=(-1)^p(1+x+\cdots+x^p)\), \(A_{st}=(-x)^p\), and containment multiplicities \(\prod_i\binom{z_i}{y_i}\). For each of the 40 polynomials, the square-free degree was \(r-1\) and the Sturm variations at \((-\infty,0)\) were \((r-1,0)\). Separately, each gamma polynomial \(G\) had variations \((\deg G,0)\). The two rank oracles differed by \(+1\) exactly on occupancy vectors with complement support \(XYZ\), as required by relaxation.

The smallest normalized Newton ratio occurred at **\((3,4,4)\), index \(i=4\)**, for both inputs:

| Input | Exact minimum \(c_i^2/(c_{i-1}c_{i+1})\) | Approx. |
|---|---:|---:|
| Non-Pappus | \(84360352551449599680512/39348131176515841601775\) | 2.143948 |
| Pappus | \(6442186401063152779778/3005361505275938649555\) | 2.143565 |

Relaxing \(XYZ\) **increased** the minimum ratio in all 19 pairs with at least one expanded class, moving it away from the failure threshold of 1. The sole reversal was the unexpanded pair \((1,1,1)\), where the exact gamma polynomials were \(48+1739t+3442t^2\) (non-Pappus) and \(47+1687t+3306t^2\) (Pappus). This rules out the tested family as a source of counterexamples in the stated range; it does not settle Conjecture 7.3 in general.
