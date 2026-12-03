REPORT:
**No counterexample exists in the specified search.** Across the six primes and 19 subgroup conjugacy classes, the exact enumeration tested 237 coset graphs of valency at most 12: 130 single symmetrized orbitals and 107 unions of two. Of these, 10 were disconnected, 145 had diameter below five, and 80 had diameter at least five but failed the distance-regularity test. The two survivors both had the Biggs–Smith intersection array, and both attained the maximum in (2) strictly at \(i=d=7\). No two-orbital union survived.

**Reconstruction.** Both survivors have \(G=\mathrm{PSL}(2,17)\), \(H=\langle t,s\rangle\cong S_4\), and 102 vertices. Writing matrices as row-major tuples modulo 17 up to sign, take \(t=(0,1,16,0)\) and either row below. Join \(xH\) to \(yH\) when \(x^{-1}y\in HgH\cup Hg^{-1}H\).

| \(s\) | \(g\) |
|---|---|
| \((0,2,8,1)\) | \((0,3,11,15)\) |
| \((2,3,9,14)\) | \((0,1,16,2)\) |

**Exact certificate.** Counting inward, lateral, and outward neighbors at every vertex of each BFS layer gave \(\{3,2,2,2,1,1,1;\,1,1,1,1,1,1,3\}\) in both cases. The layer characteristic polynomial is
\[
x(x-3)(x-2)(x^2-x-4)(x^3+3x^2-3).
\]
Sturm counts isolate the second-largest root \(r=(1+\sqrt{17})/2\) in \((146/57,187/73)\). Recurrence (7) gives the following interior comparisons, where \(M_{i,e}=i^2(1-u_e(r))-e^2(1-u_i(r))\). A positive entry would mean that \(i\) beats \(e\).

| Interior \(i\) | \(M_{i,6}\) | \(M_{i,7}\) |
|---|---:|---:|
| 4 | \(3r-53/3<0\) | \((97r-493)/12<0\) |
| 5 | \(1/3-3r<0\) | \((13r-157)/6<0\) |

Finally, \(M_{6,7}=9r-115/3<0\). Thus **each interior distance loses to both endpoints**, and 7 beats 6. This rules out the proposed orbital search as a source of counterexamples; it does not settle the conjecture for other graphs.
