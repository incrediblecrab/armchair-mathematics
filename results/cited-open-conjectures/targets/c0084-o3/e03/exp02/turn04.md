REPORT:

**The proposed affine \(C_2\) family gives no counterexample for any \(n\ge0\).** In fact, a stronger statement holds: every zero-defect base \(x\le w_n\) has zero defect everywhere in \([x,w_n]\). For \(n\ge1\), exactly \(56n\) bases have zero defect, and their maximum distance below the top is \(2n+5\). The conclusion is not a bounded-height or sampled-parameter result.

**Exact certificate.** Use the alcove point \(E=(2,1)\), translation unit \(8\), and simple mirrors \(X=4,\ X=Y,\ Y=0\), numbered \(0,1,2\). Write an element as \(g(E+8p)\), where \(g\) is a signed permutation and \(p=(i,j)\in\mathbb Z^2\). For each of the eight \(g\), the interval below \(w_n\) consists exactly of \(p\in P_n\), where
\[
-2n\le i,j\le2n-1,\qquad -3n\le i+j\le3n-1,\qquad |i-j|\le3n.
\]
I verified this by subword induction: \(w_n=D^n21\) with \(D=1210210210\). Starting from the enumerated \(n=1\) interval, the ten updates \(A\gets A\cup s_iA\), in reverse digit order of \(D\), gave exactly the proposed \(n+1\) interval as a symbolic integer-set identity for all \(n\ge1\).

For \(a\in\{(1,0),(0,1),(1,1),(1,-1)\}\), the chord \((p+\mathbb Za)\cap P_n\) counts the incident reflections in that direction, one per lattice point. Summing the four chord sizes and subtracting \(10n+2\) gave the following complete zero locus, independent of \(g\):

| Range of integer \(k\) | Zero-defect translations \(p\) |
|---|---|
| \(-n\le k<n\) | \((-2n,k),\ (k,-2n)\) |
| \(-2n\le k<-n\) | \((k,3n+k)\) |
| \(n\le k<2n\) | \((k,k-3n),\ (k,3n-1-k)\) |

Finally, for each \(g,a\), I tested whether a listed \(p\) could have an **upward** edge to an unlisted \(p'=p+ka\in P_n\). The target alcove is \(g h_a(E+8p')\), with \(h_a\) the finite reflection normal to \(a\). **All 32 integer relations were empty** with \(n\ge1\) left free, using strict Coxeter-length increase to orient the edge. Since any positive vertex above a zero base would require a first zero-to-positive edge on a saturated chain, this rules out every hidden vertex. At \(n=0\) the four interval vertices all have degree \(2=\ell(w_0s_1s_2)\). The corrected lookup statement therefore holds throughout this family; the computation does not settle other affine \(C_2\) tops.
