**I know of no counterexample.** The direct computational precedent I recall is Bóna, Lackner and Sagan, *Longest increasing subsequences and log concavity*, which verified Chen’s inequality through \(n=50\). That favors the conjecture, but it does not cover the proposed ranges. From memory, I would use these three classical constructions:

1. **First correction: Jacobi–Trudi straightening and the hook-length formula.** At the first in-range onset, \((n,k)=(52,25)\), there is a small explicit test case. For \(h=24\), the correction shapes are exactly \((27,25),(26,25,1),(25,25,2),(25,25,1,1)\). For \(h=25\), the sole correction is \((26,26)\), contributing \(\bigl(\binom{52}{26}/27\bigr)^2\); for \(h=26\), there is none. This tests all three neighboring corrections independently of the general enumeration. There is also a sign shortcut: at \(d=-2,-1\), only the **left** count is reduced, so correcting the counts can only *increase* the gap. If the uncorrected gap is nonnegative, the first place the correction can overturn it is \(d=0\).

2. **Right shoulder: Gessel’s Bessel determinant.** An exact check independent of the Toda iteration is
   \[
   F_h(z)=\det\!\left[I_{i-j}(2\sqrt z)\right]_{i,j=1}^{h},
   \qquad
   P_{n,h}=(n!)^2[z^n](F_h-F_{h-1}).
   \]
   I would use this to recheck the triple at the smallest ratio found by the scan. The Baik–Deift–Johansson limit explains the choice of center \(2\sqrt n\), but convergence of the rescaled distribution does not determine the sign of a second difference of three adjacent point masses.

3. **Height mixing: RSK transposition and the hook family.** Two exact checks on \(W[j,h]\) are more discriminating than the total \(n!\): transposition forces \(W[j,h]=W[h,j]\), and on the boundary \(j+h=n+1\) the only shape is the hook \((j,1^{h-1})\), so \(W[j,h]=\binom{n-1}{h-1}^{2}\). On the opposite boundary \(jh=n\), the only shape is the rectangle \((j^h)\). These checks distinguish errors in the height slices that would disappear after summation. A negative \(D-B\) would show that mixing weakens the inequality at that index; only a negative full \(D\) would refute Chen’s statement.

I do not know a published exact triple with negative gap, and none of these constructions by itself supplies one.
