REPORT:
**No counterexample in the specified family.** Across all 20 choices of \((h,r)\), there were 2,430 orbit-representative cycles, of which 1,707 changed the depth histogram. Exactly 1,682 gave \(\rho(T)>\rho(C)\). The other 25 produced trees isomorphic to \(C\) after forgetting the root; these were exactly the 25 moves with a negative trial Rayleigh change.

All 1,682 strict comparisons were certified with \(x=D_C^6\mathbf1\): integer cross-multiplication gave
\[
\rho(T)\ \ge\ \frac{x^\top D_Tx}{x^\top x}\ >\ \max_i\frac{(D_Cx)_i}{x_i}\ \ge\ \rho(C).
\]
The 25 ties were verified by exact unrooted tree isomorphism, not by overlapping spectral bounds.

For the nearly full partial branch, \(r=2^h-2\), the minimum gap narrowed but stayed positive: the floors of \(10^6[\rho(T)-\rho(C)]\) at the minimum were \(824423,806023,798409,795555,794795\) for \(h=4,\ldots,8\). The last near miss is reproducible on \(n=1276\) vertices: label \(C\) from \(0\) with parent \(p(v)=\max(0,\lfloor(v-2)/2\rfloor)\) for \(v>0\), then change the parents of \((10,17,8)\) from \((4,7,3)\) to \((7,3,4)\). Exact power bounds give \(10^6\rho(C)\le18\,291\,622\,342<18\,292\,417\,136\le10^6\rho(T)\).

The mixed-depth cycle hypothesis is ruled out over the requested range. This favors the conjecture without proving it in general.
