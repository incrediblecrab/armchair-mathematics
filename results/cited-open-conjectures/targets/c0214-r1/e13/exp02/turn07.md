REPORT:

**No counterexample was found.** All 861 proposed dilations with \(1\le a,b,c,d\le6\) and \(13\le N=a+b+c+d\le24\) had nonzero kernels with nonnegative Bernstein coefficients. Thus **every finite corner hook on every one of these cores has a strictly positive linear coefficient**. For the unhooked dilations, all 72,240 positive-degree coefficients were strictly positive. The hook search is therefore ruled out as a linear witness on this family; the unrestricted conjecture remains open.

For the specified seed \((13,12,11,9,8,7,5,4,3,1)/(10,6,2)\), write \(K=\sum_j B_jx^j(1-x)^{24-j}\). Its only nonzero entries are
\[
(B_9,\ldots,B_{15})=(2,44,590,2824,590,44,2).
\]
Thus \(K(1/2)=1/4096\), the unhooked linear coefficient is \(69827/1115464350\), and the \((p,r)=(2,2)\) hook has linear coefficient \(21293/5881539300\). Both coefficients were independently recovered by counting strict chains of sublevel ideals and summing \(\sum_{k\ge1}(-1)^{k-1}c_k/k\). Among 33,103 complementary cuts tested—all admissible cuts at widths 13–16 and all admissible three-part cuts at widths 17–24—the kernel was positive throughout \((0,1)\) for all 20,410 connected shapes and identically zero for the 12,693 disconnected shapes.

**The exhaustive check also extends the all-degree result from width 12 to width 15.** Splitting the inclusion matrix \(Z\) at the marked top-right cell gives diagonal blocks \(A\) and crossing block \(X\). At degree \(D=2N-2\), the Bernstein coefficient matrices were computed exactly from
\[
P_0=A^{-1}X,\qquad P_j=\binom{D+1}{j}P_0-A^{-1}P_{j-1}A,
\]
using reflection for the upper half. No negative entry occurred. At widths 13, 14 and 15 this covered respectively 5,490,811, 21,091,711 and 81,266,611 connected cores after trimming empty boundary rows. At width 15 the full staircase uniquely minimized the positive linear coefficient, at \(2048/145422675\). Since every subinterval also has width at most 15, \(\log Z\) is entrywise nonnegative there; \([t^j]Z^t=(\log Z)^j/j!\) then certifies every coefficient, not just the linear one.
