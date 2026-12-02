REPORT:

No counterexample was found. All **24,809 core-deleted matroids** and their 24,809 undeleted controls had exactly \(r-1\) distinct negative zeros. The search covered all positive branch dimensions in ranks \(5\)–\(24\): 2,840 two-branch tuples and 21,969 three-branch tuples, up to branch permutation. It included every assignment \(q_i\in\{2,4,16,256\}\) for \(k=1\), and every common \(q\in\{2,3,4\}\) for \(k=1,2,3\).

**Exact certificate.** I grouped flats by \((t;b_1,\ldots,b_m)\), omitting nonzero core flats only in the deleted model. Writing \(H^*(x)=(1+x)^{r-1}\Gamma(x/(1+x)^2)\) and \(d=\lfloor(r-1)/2\rfloor\), every grid case gave \(\deg\Gamma=d\), \(\Gamma(0)>0\), constant derivative gcd, and Sturm endpoint variations **\((d,0)\)** at \((-\infty,0)\). Each negative \(\Gamma\)-root gives two distinct negative reciprocal \(H^*\)-roots; the sole remaining root is \(-1\) when \(r\) is even.

For a reproducible unequal-field case, take \(k=1\), \((a_1,a_2)=(3,1)\), \((q_1,q_2)=(2,256)\), embed the binary branch in \(\mathbb F_{256}\), and delete the common point. Möbius inversion gives \(\mu_{\hat0\hat1}=-16376\). The reduced sign-twisted reversed kernel has ascending coefficients \((1,-269,3633,-14386,16376)\); convolution gives
\[
H^*(x)=16376+173082x+347252x^2+173082x^3+16376x^4.
\]
Direct Sturm variations on this quartic are \((4,0)\).

**Beyond the finite grid**, symbolic computation certified both models for all admissible field sizes in ranks \(5\)–\(8\) with two or three branches: after substituting \(q_i=2+u_i\) (a common \(u\) for \(k>1\)), every \(\Gamma\)-coefficient and its quadratic or cubic discriminant had nonnegative coefficients and positive constant term. At rank \(5\), deletion strictly lowered \(B^2/(4AC)\) for \(\Gamma=A+Bz+Cz^2\) in all six dimension profiles, but the ratio remained **strictly above \(3\)**, versus the failure threshold \(1\). For \(k=1\) and all \(a_i=1\), common rational sign separators also certified every admissible field assignment through **64 branches**. The tested family thus looks unpromising as a source of counterexamples; this supports, but does not prove, Conjecture 7.3.
