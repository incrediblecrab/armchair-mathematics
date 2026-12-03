REPORT:

No counterexample among the uniform enlargement and all 24 directed transfers. All **1,427 nonconstant coefficients** of the 25 polynomials were strictly positive, and every constant term was zero. This rules out the proposed transfers as counterexamples, not the general conjecture.

The transfer \(7\to5\) gave both the largest \(O/E\) and the smallest linear coefficient. Its block sizes are \((2,2,2,2,3,2,1)\), giving the 64-cell shape
\[
\lambda=(14,13,12,11,9,8,7,6,3,2,1),\qquad \mu=(8,7,4,3).
\]
Its exact distance from crossing was
\[
1-\frac OE=\frac{19845678968658083856}{1237412640431559839296584503417409447078481}>0.
\]
Despite that gap of only \(1.60\times10^{-23}\), its linear coefficient \(100999/3346393050\) was only \(2.35\%\) smaller than the uniform control’s \(310283/10039179150\).

In **nine of the twelve reverse pairs**, moving one unit from an outer block to a middle block raised \(O/E\) above the control, while the reverse lowered it. In the other three pairs, the control beat both directions: \(3\to2\) beat \(2\to3\), \(3\to6\) beat \(6\to3\), and \(2\to4\) beat \(4\to2\).

For every shape, independent proper-chain counts \(C_j\) agreed with the row-major descent counts \(A_k\) at every \(j\):
\[
C_j=\sum_{k=0}^{j-1}A_k\binom{d-1-k}{j-1-k}.
\]
Relabeling entries into \([t]\), a filling using \(j\) distinct values determines a chain of \(j\) proper inclusions. Thus \(\lvert\mathrm{ShPP}_{\lambda/\mu}(t-1)\rvert=\sum_j C_j\binom tj\); expanding this polynomial over the rationals gave the coefficient signs above.
