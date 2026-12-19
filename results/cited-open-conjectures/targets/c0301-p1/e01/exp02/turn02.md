REPORT:

**No counterexample in 507 exact coefficient comparisons.** For \(n=2\) and each boundary \((a,1,a)\) tested, the path count and product agree at every degree from \(0\) through \(N=12M\), inclusive. The table gives common coefficients at the first and last occurrences of the doubled theta residue and at the cutoff.

| Boundary | \(M\) | \(N\) | \([q^{M/2}]\) | \([q^{N-M/2}]\) | \([q^N]\) |
|---|---:|---:|---:|---:|---:|
| \((1,1,1)\) | 10 | 120 | 6 | 647,487,216 | 1,099,480,393 |
| \((2,1,2)\) | 14 | 168 | 17 | 575,864,872,803 | 1,149,756,438,455 |
| \((3,1,3)\) | 18 | 216 | 40 | 148,965,722,675,007 | 339,356,027,814,791 |

The array transfer started at \((u,v)=(a,a)\) and allowed a transition to \((U,V)\) with middle frequency \(w\) exactly when \(w+\max(u,U)+\max(v,V)\le 2a+1\). This is the largest path sum through that middle cell; the fixed path through label \(-1\) has sum \(2a+1\). Independently, the integer product expansion retained **both** numerator factors at every degree congruent to \(M/2\bmod M\).

The doubled residue therefore produces no discrepancy over twelve full periods for any tested boundary. This rules out the proposed counterexample in that range and supports, but does not prove, Conjecture 4.2.
