**The moment-only LP is feasible for every proposed rotated-square enlargement.** That family can still give a counterexample, but the certificate must use force balance. I don’t know a classical result that decides Conjecture Σ, and I don’t have a certified counterexample. The following classical constructions give useful exact reductions.

1. **Rotated square: two-point moment interpolation.** Write each contact segment as \(x=s(n+\tau m)\), where \(s=\pm1\) and \(-L\le\tau\le R\). For all the proposed choices, \(1\le L\le5/4\) and \(R\ge1\). The dictionary contains \(-L,R\) as endpoints and \(\tau=3/4\) as the intersection with \(u=0\). A mean-zero law on \(\{-L,z\}\) has variance \(Lz\). Thus the laws for \(z=3/4\) and \(z=R\) have variances \(3L/4\le15/16\) and \(LR\ge1\), respectively. Mix them to get variance exactly one on each segment, then give each segment mass \(1/2\). The resulting dictionary law has mean zero and covariance \(nn^\top+mm^\top=I\). This is an exact rational witness for the moment step, **not** a design certificate.

2. **Triangle: supporting-normal cuts and one-dimensional flows.** Work before \(T\), and put \(k=25/16\), \(c=7/128\), \(D=v-ku+c\). On the lower contact side \(D=0\), dotting (2.1) with the outward normal \((k,-1)\) shows that a positive-mass site must satisfy
   \[
   u\le\frac{\rho c}{k(\rho-1)}=\frac{7\rho}{200(\rho-1)}.
   \]
   This excludes the right vertex at all nine test parameters. On the upper side the only remaining dictionary abscissae are \(l,0\): the hub discriminant is negative, and for either upper-side vertex with abscissa \(t\), the leaf polynomial factors as \((u-t)((\rho-1)u+\rho)\). Moreover, the two upper masses are **forced**. Writing \(D_t=D(t,t+1)\), the target moments give
   \[
   p_l\,lD_l=E[uD]=-7/256,\qquad p_lD_l+p_0D_0=E[D]=c.
   \]
   There is no need to retain a complete graph on the lower side. After choosing the upper-to-lower conductances, let \(f_i\) be the remaining horizontal force demand at the lower sites, sorted by increasing \(u_i\). Nonnegative lower-side conductances exist exactly when \(\sum_i f_i=0\) and every proper prefix sum is nonpositive: the consecutive edge \(i,i+1\) can carry conductance \(-\sum_{j\le i}f_j/(u_{i+1}-u_i)\). This elementary flow cut criterion leaves a smaller LP for an exact Farkas certificate.

3. **Parabolic arc: the classical Hahn birth–death chain.** The relevant Hahn parameters are \(\alpha=\beta=-1/2\), the discrete counterpart of the Chebyshev family. On \(i=0,\ldots,n\), take upward rates \(b_i=(i+\tfrac12)(n-i)\) and downward rates \(d_i=i(n-i+\tfrac12)\). The reversible masses are
   \[
   p_i=4^{-n}\binom{2i}{i}\binom{2(n-i)}{n-i}.
   \]
   For the stated coordinates, direct substitution gives \(Qu=-u\) and \(Q(2u^2-1)=-4(2u^2-1)\). Thus \(J_{i,i+1}=p_i b_i\) supplies the conductances from Definition 2.1, unchanged under common dilation. On the upper-bound side, classical **Sturm root isolation** suffices to check a proposed finite dual exactly: every vertex–side leaf equation is at most quadratic in the side parameter. A numerical dual can suggest the certificate; the algebraic sign checks and a strict score gap are what make it one.
