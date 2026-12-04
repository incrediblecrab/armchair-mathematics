REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The entire affine Walsh orbit of the sharp ten-bit gate has maximum squared weighted ratio exactly \(1\).** Thus no parity shift and invertible XOR change of this gate gives a strict amplification win, even with ten independently chosen nonnegative weights. Equality is attained by a balanced affine image that is a four-way selector.

For weights \(u_i\ge0\), write
\[
D(u)=\max_{\widehat g(S)\ne0}\sum_{i\in S}u_i^2,\qquad
N(u)=\sum_i|\widehat g(\{i\})|u_i .
\]
The exclusion is \(N(u)^2\le D(u)\). The full-orbit upper bound uses exact rational computation and the argument below; the finite Lean results are identified separately.

**Requested single-shear screen.** The Walsh table has 939 zero masks. Among all \(939\cdot91=85{,}449\) balanced shift/basis pairs, exactly 91 have at least eight contributing singletons: the zero shift in every basis. Every skipped pair has total absolute singleton mass at most \(1\), which suffices because every contributing singleton is itself supported, so \(u_i\le\sqrt{D(u)}\) there.

The 91 retained cases and 45 heavy pairs gave 4,095 cases but only 18 distinct profiles. Write \(A,B\) for the light and heavy singleton masses in units of \(1/16\). A supported row with \(\ell\) light and \(h\) heavy bits bounds the squared ratio by
\[
\frac{(A+Bt)^2}{256(\ell+ht^2)}.
\]
For \(h>0\), its supremum on \(t\ge1\) is at \(1\) if \(B\ell\le Ah\), and otherwise at \(B\ell/(Ah)\). Taking the best certifying row in each case gave a worst bound of **\(289/320\)**, attained by the unsheared gate at \(t=1\).

**Why the unrestricted orbit can be screened.** Regard masks as vectors over \(\mathbb F_2\). Let \(o\) be the center bit. Let \(D_j\) consist of all masks on peripheral triple \(j\) with their parity copied into the center bit, and let \(E_j\subset D_j\) be its even-triple-parity subspace. The exact support is the union of three affine 5-flats
\[
F_j=o+D_j+E_{j+1},\qquad j\bmod 3.
\]
In units of \(1/16\), the absolute coefficients are \(7\) at \(o\), \(3\) on \(H_j=o+(D_j\setminus E_j)\), \(2\) on \(M_j=o+(E_j\setminus\{0\})\), and \(1\) on the remaining points \(L_j\) of each \(F_j\). Here the points removed from \(F_j\) to obtain \(L_j\) are precisely \(o,H_j,M_j,M_{j+1}\). The three flats have 32 points each, pairwise intersections of size four, and common intersection \(\{o\}\), giving 85 supported masks. This description follows from the triple Walsh transforms: the all-opposite event has transform \((-1)^{|a|}/8\), and the mixed event has transform \(6/8,0,-2/8\) at zero, odd, and nonzero even masks respectively. The three flip events are disjoint, so their contributions add.

Under an affine mask map, the images of the contributing singleton masks are affinely independent. Let \(c_0,h_j,m_j,l_j\) count these images in the ten classes above. Besides total count at most ten and \(c_0\le1\), affine independence gives
\[
h_j\le3,\qquad c_0+m_j\le3,\qquad c_0+h_j+m_j\le4,\qquad
c_0+h_j+m_j+m_{j+1}+l_j\le6.
\]
These are dimension-plus-one bounds in \(H_j,o+E_j,o+D_j,F_j\), respectively. Enumerating all profiles satisfying them can include unrealizable profiles but cannot omit a realizable one.

For each profile the following construction supplies a certificate without knowing the actual basis:

1. Choose a flat \(F_j\) containing at least one selected singleton image. Take all selected images in it if their count is odd. If it is even, omit one, uniformly within a chosen nonempty class. Their XOR belongs to \(F_j\).
2. Also take the selected images in \(H_{j+1}\), omitting one uniformly if necessary to make their number even. Their XOR is in \(E_{j+1}\), so adding it preserves \(F_j\). The combined number is odd; hence the affine map takes the XOR of the corresponding singleton masks to this supported point. This gives a distribution of genuinely supported rows.
3. Mix such distributions. If \(p_a\) is the inclusion probability of each coordinate of class \(a\), \(c_a\) its count, and \(v_a\in\{7,3,2,1\}\) its numerator, averaging row costs and applying Cauchy–Schwarz gives
\[
N(u)^2\le D(u)\,\frac1{256}\sum_{a:c_a>0}\frac{c_av_a^2}{p_a}.
\]
Only mixtures with positive \(p_a\) on occupied classes were accepted.

Profiles with numerator sum at most 15 already give \(N(u)^2\le(225/256)D(u)\) by the singleton rows. Above that cutoff there were **14,083 profiles modulo cyclic rotation**. Turn 6 certified **14,082** at or below \(925/1024\). The mixture search used floating point only to choose the next row; every accepted bound was checked as a rational inequality from integer row multiplicities. For the original profile, the explicit mixture includes the center and two uniformly chosen members of each of two cyclically adjacent occupied heavy classes. Its marginals are \(1\) and \(4/9\), giving \((49+81/(4/9))/256=925/1024\). The original gate attains this bound at center weight \(28/27\) and peripheral weight \(1\).

**The exceptional profile explains why a strict full-orbit bound failed.** It has \(c_0=h_0=h_1=h_2=1\) and all other counts zero. Its numerator sum is \(7+3+3+3=16\), so the singleton-row argument gives \(N(u)^2\le D(u)\). This is sharp: use the center and one representative of each triple as four data bits, and use the two XOR differences from each representative as six address bits. This is invertible. A triple is uniform exactly when its address pair is zero. If a uniform triple is followed cyclically by a mixed one, the gate outputs that uniform triple’s representative; otherwise it outputs the center. There is at most one such transition. Of the 64 addresses, 28 select the center and 12 select each representative. Thus the gate is balanced, its data singleton numerators are \(448,192,192,192\) over 1024, and every supported mask contains exactly one data bit. Giving the data bits weight one and the address bits weight zero yields **\(N(u)=D(u)=1\)**.

**Lean status.** The exact definitions and auxiliary transform proofs are in the compiled blocks of Turns 5 and 7. With the Turn 5 definitions, the single-shear certificate lemmas compiled as:
```lean
theorem nonzeroShift : ∀ r : Fin 6, ∀ v : Fin 1024, v.val ≠ 0 → w v.val = 0 →
    ∑ i : Fin 10, singletonNumer r v.val i ≤ 16 := by
  decide

theorem zeroShift : ∀ r : Fin 6,
    (∀ k : Fin 27, w (shear r (shear r (face k))) ≠ 0) ∧
    (∀ i : Fin 10, 0 < exposure r i ∧
      54 * singletonNumer r 0 i ^ 2 ≤ allowance r i * exposure r i) ∧
    ∑ i : Fin 10, allowance r i ≤ 512 := by
  decide
```
Here the six bases are representatives under cyclic triple rotation and permutations within triples. In `zeroShift`, the 27 supported rows give marginals `exposure r i / 27`; the allowance inequalities therefore bound the Cauchy–Schwarz certificate by \(512/(2\cdot256)=1\).

With the Turn 7 definitions, the selector identity and endpoint compiled as:
```lean
theorem isSelector : ∀ (x : Fin 16) (y : Fin 64),
    oldBit x y = x.val.testBit (pick y).val := by decide

theorem endpoint :
    (∀ (s : Fin 16) (t : Fin 64), num s t ≠ 0 →
      (∑ i : Fin 4, (s.val.testBit i.val).toNat) = 1) ∧
    (∑ i : Fin 4, (num ⟨2^i.val % 16, Nat.mod_lt _ (by decide)⟩ 0).natAbs) = 1024 := by
  constructor
  · intro s t h
    obtain ⟨i, hi⟩ := supported s t h
    rw [hi]
    exact (show ∀ j : Fin 4,
      (∑ k : Fin 4, ((2^j.val : ℕ).testBit k.val).toNat) = 1 by decide) i
  · simp only [dataNumerators]
    decide
```
These Lean results concern explicit integer Walsh numerators. The full-orbit profile enumeration was not formalized against `Problem.fourierCoeff`. This orbit is exhausted for the strict weighted-gadget criterion; the calculation gives no bound for arbitrary Boolean gates.
