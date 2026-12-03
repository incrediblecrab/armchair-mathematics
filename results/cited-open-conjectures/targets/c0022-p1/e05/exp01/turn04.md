REPORT:

No counterexample survived. **1,337 formal lift arrays had an interior score strictly above both endpoints, but all 1,337 failed the full-spectrum multiplicity test.** The hypothesis is ruled out for the tested parameters, not for all antipodal covers.

| Fold screen, \(m=4,5,6\) | Distinct base arrays | Lift parameters tested | Strict reversals | Reversals with integral multiplicities |
|---|---:|---:|---:|---:|
| Hamming, Johnson, cube variants, Odd, cycles, polygon flags and other examples | 167 | 2,044 | 370 | 0 |
| Grassmann, bilinear forms, Hermitian forms and dual polar, tested field sizes with \(k\le4096\) | 63 | 27,602 | 967 | 0 |

For each lift, integer Jacobi-minor sign counts verified that the largest near-half root was the **second-largest full shell eigenvalue**. Score comparisons used exact signs, not rounded eigenvalues.

**An exact false positive:** take the flag graph of \(W(3,16)\) as fold and set \((d,r,t)=(9,2,15)\). The proposed array is
\[
\{32,16,16,16,15,2,1,1,1;\;1,1,1,2,15,16,16,16,32\}.
\]
Its formal \(\theta_1=x\) is the root of \(x^3-30x^2+161x+480\) in \((429/20,1073/50)\). The recurrence gives \(u_1=x/32\) and \(u_2=(x^2-15x-32)/512\). Using \(u_{9-j}=-u_j\), the signs of \(R_7-R_8\) and \(R_7-R_9\) are respectively the signs of
\[
-4x^2+109x-352,\qquad -81x^2+1215x+11296,
\]
both strictly positive throughout that interval.

Yet the two irreducible factors for the new eigenvalues are \(x^2-15x-32\) and the cubic above. Their conjugate roots would have positive integer multiplicities \(a,b\), constant within each factor. The trace on the new eigenspace would then be \(15a+30b>0\), whereas it must be zero: both the full and folded adjacency matrices have trace zero. **The array cannot be realized.**

The binary voltage computation independently rejected the flag examples. After vertex switching, the short-cycle equations had rank \(65{,}536\) and nullity zero for \(W(3,16)\) at \(d=9\), and rank \(117{,}649\) and nullity zero for the split hexagon \(H(7)\) at \(d=13\). Only the disconnected lift remained. For \(H(7)\) at \(d=12\), the required \(c_6=1\) forced three cycle voltages to be one, but their cycle vectors summed to zero.

All 967 reversals in the second screen came from diameter-13 double lifts of dual polar graphs. There is also a field-size-independent obstruction here: in a rank-\(m\) dual polar graph, adjacent last-shell vertices \(Y,Y'\) have a common neighbor one shell nearer the root \(Z\). Indeed, \(S=Y\cap Y'\) has dimension \(m-1\); choose nonzero \(z\in Z\cap S^\perp\) and take \(S+\langle z\rangle\). Thus every length-\((2m+1)\) fundamental cycle of a breadth-first tree splits, modulo two, into a triangle and cycles of length at most \(2m\). Requiring zero voltage on cycles shorter than \(2m+1\) kills every binary voltage class. **Odd-diameter double lifts of dual polar folds are therefore a dead end for this hypothesis, even beyond the numerical screen.**
