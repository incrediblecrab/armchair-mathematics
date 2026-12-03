I know of no counterexample. The illustrative prime \(p=23\) actually **satisfies** the conjecture: \(c=-9\equiv14\) is a nonresidue, and Bonnet’s recurrence gives
\[
(Q_0(14),\ldots,Q_{11}(14))\equiv(1,1,9,22,9,17,11,19,9,18,13,21)\pmod{23}.
\]
Thus the hits at \(-1\) and \(-4\) do not extend even to the third filter column.

Three classical techniques bear directly on the proposed searches:

1. **Fixed columns: generalized central trinomial coefficients.** For integer \(s\), form the integer \(A_r(s)=[U^r](U^2+2sU+s^2+1)^r\). The Legendre generating function gives the exact identity
   \[
   A_{2k}(s)=(-4)^kQ_{2k}(-s^2),\qquad
   A_{2k+1}(s)=2s(-4)^kQ_{2k+1}(-s^2).
   \]
   For odd \(p\nmid s\), the prime divisors of \(A_r(s)\) therefore detect precisely the desired hits. This also gives an integer coefficient-extraction check independent of the modular recurrence. The three columns need only share a prime divisor, not a row index; the bound \(r\le(p-1)/2\) must still be checked for each hit.

2. **Torus blocks: Deuring’s Legendre-family Hasse invariant gives a guaranteed control.** For \(n=(p-1)/2\), the Hasse invariant of \(y^2=u(u-1)(u-z)\) is \((-1)^nD_n(z)\). At a primitive sixth root \(z\), the curve has \(j=0\), which is supersingular for \(p\equiv5\pmod6\). Hence **\(\Phi_6\mid D_n\bmod p\)** for every prime in the proposed \(-1\bmod840\) search. Here \(z+z^{-1}=1\), so the corresponding column is \(c=(z+z^{-1}+2)/(z+z^{-1}-2)=-3\). This block is a control, not evidence of unusual coverage. For larger \(d\), divide \(D_r\) by \(\Phi_d\) over \(\mathbb Z\): a prime covers the whole block in that row exactly when it divides **every** remainder coefficient. Divisibility of the resultant alone detects only a shared root.

3. **Higher-genus rows: the classical Hasse–Witt matrix gives a scalar check.** Write \(a_k=[T^k]F(T)^n\). For prime \(d\) and \(p\) primitive modulo \(d\), the matrix \(H\) of the proposed curve is supported on one cycle, so over \(\mathbb F_p\)
   \[
   H^{d-1}=\left(\prod_{i=1}^{d-1}a_{\lfloor pi/d\rfloor}\right)I.
   \]
   Coefficient reversal gives \(a_{2n-k}=c^{k-n}a_k\), so the scalar vanishes exactly when one of the proposed **half-set** of rows hits \(c\). This explains why nilpotence tests each family; I know of no classical result implying that the hits for \(d=11,19,31\) are complementary.

These give one exact surviving column at \(23\) and one guaranteed torus block throughout a search family, but no prime for which every nonresidue is hit.
