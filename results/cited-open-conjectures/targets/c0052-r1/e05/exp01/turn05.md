REPORT:

No counterexample found. **Every reachable \(H\) for all 131,071 ordered compositions of sizes \(1\le N\le17\) is hyperbolic in direction \((1,1,1)\).** The stronger hypothesis also holds for the entire unbounded family \((r,1^k)\), \(r\ge1,\ k\ge0\). This supports the paper’s row conjecture but does not settle it for arbitrary compositions.

**Exact finite computation.** After removing identical \(H\)’s and trailing singletons with certified parents, 32,768 nonconstant pencils required direct testing. For every one, \(\operatorname{disc}_s H(s+w,s+1,s-1)\), computed by integer interpolation in \(w^2\), had **no zero on \(w\ge0\)**. Thus each pencil had just one chamber. At \(w=1\), exact Sturm counts gave \(\lfloor N/2\rfloor\) distinct real roots in every case, totaling 251,222 roots. Constant leading coefficient prevents roots from escaping to infinity. Another 50 pencils, five at each of \(N=18,20,24,28,32,36,40,44,48,52\), passed the same whole-axis test.

For a reproducible example, \((3,2,3)\) gives \(h_1(s)=7700s^4+7592s^3-5184s^2-5368s-276\), with Sturm variations \((4,0)\) at \((-\infty,+\infty)\). Its actual \(i=0\) row is \(P(t)=t^4+284t^3+1060t^2+284t+1\). Writing \(q=t+t^{-1}\) gives \(P(t)/t^2=q^2+284q+1058\); both roots \(-142\pm\sqrt{19106}\) are below \(-2\), certifying four distinct negative row zeros.

**Unbounded certificate.** For one block, the exact identity is
\[
rH_{(r)}(X,Y,Z)=[v^{r-1}]L_{r-1}(X,v)\,C_r(Y,v)\,C_r(Z,v).
\]
Here \(L_m(q,v)\) and \(C_m(q,v)\) are products of factors \(q+4v\cos^2\theta_j\), for \(1\le j\le\lfloor m/2\rfloor\), with angles \(j\pi/(m+1)\) and \((2j-1)\pi/(2m)\), respectively. Every factor is real stable, and coefficient extraction preserves stability. The identity agreed coefficientwise with forest insertion through \(r=80\) and with literal enumeration of all 23,713 plane trees for \(1\le r\le10\).

To derive it for every \(r\), set \(v=uX_uY_uZ_u\) in the forest substitution \(X_u=x+uY_uZ_u\) and its cyclic partners. Then \(X_u=A_x^+=(x+\sqrt{x^2+4v})/2\). Scalar Lagrange inversion gives
\[
rF_{(r)}=[v^{r-1}]\frac{(A_x^+A_y^+A_z^+)^r}{\sqrt{x^2+4v}}.
\]
The conjugate \(A_x^-\) is \(O(v)\), so one may subtract \((A_x^-)^r\) in the \(x\)-numerator and add the conjugate powers in the \(y,z\) factors without changing the coefficient. These differences and sums give exactly \(L_{r-1},C_r,C_r\) after removing the parity prefactors.

Finally, singleton insertion sends a pencil \(h\) to \(h+2(s+w)h'\) or \(2sh+2(s^2-1)h'\), according to parity. Multiplying the outputs by \(h\) gives \(((s+w)h^2)'\) and \(((s^2-1)h^2)'\), respectively. Rolle’s theorem therefore certifies every trailing singleton, with no bound on \(k\). The unresolved step is insertion of a nonsingleton block after a general certified prefix.
