REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The proposed search is exhausted for weights in \(\{2,3,4\}\) through 14 inputs:** every Boolean \(f\) of degree at most four in that range satisfies
\[
\left(\sum_i r_i|\widehat f(\{i\})|\right)^2
\le
\max_{S:\widehat f(S)\ne0}\ \sum_{i\in S}r_i^2.
\]
This is an exact computational exclusion followed by two short arguments, not a Lean theorem about the search. It does not use the reported all-arity quartic bound \(8L\le14\). The **short-vector realizability criterion itself was Lean-checked**.

### What the search established

At \(n=7\) with all three weights present, there were **289** multiplicity–cost cases below the trivial first-moment bound. Fifteen had no allowed odd mask; an integer dual bound excluded the other 274. No truth-table or short-vector enumeration was necessary there.

Including absent weight classes and all arities \(1\) through \(14\), Turn 5 tested **12,377** multiplicity–cost cases below the first-moment bound. Only **19** reached the projected integer search. It excluded 14; the five survivors comprised three rescalings of the same seven-input cubic problem and two quartic ideals. All five can be closed, as shown below.

Here is why the computation gives exclusions:

1. Set \(a_S=8\widehat f(S)\) and \(F=8f\). If the allowed degree is \(d\le4\), the \(a_S\) are multiples of \(g=2^{4-\max(1,d)}\). Indeed, in the \(0,1\) expansion every nonconstant coefficient is an even integer: it is a nonempty finite difference of values in \(\{-1,1\}\). Substituting \(x_i=(1-X_i)/2\) gives the claimed granularity. Parseval gives \(\sum_S a_S^2=64\). Input sign flips preserve the support and can align all singleton signs.
2. It suffices to check occurring mask costs \(D\) with \(D<(\mathbb E|\sum_i r_iX_i|)^2\); otherwise the desired bound follows by taking the expectation of \(f(X)\sum_i r_iX_i\). Also, a counterexample of minimum arity has only positive singletons: if one is nonpositive, randomly pin it. The expected remaining signed objective is at least the original objective, and no projected mask costs more than its parent. Some pinning therefore retains a strict violation.
3. For each allowed odd mask type \(u\), let \(z_u\) be the mean \(a_S\) over that weight-class orbit. The odd part \(O(X)=(F(X)-F(-X))/2\) takes values in \(\{-8,0,8\}\). Averaging on input layers \(t\) gives \(-8\le (Mz)_t\le8\), with
   \[
   M_{t,u}=\prod_j K_{u_j}(t_j;m_j),\qquad
   K_b(k;m)=\sum_\ell(-1)^\ell\binom{k}{\ell}\binom{m-k}{b-\ell}.
   \]
   Bounds previously obtained for smaller multiplicities also give valid cuts: uniformly retain the specified number of coordinates in each class and randomly pin the rest. The expected retained singleton sum in class \(j\) is the retained count times its original mean. The smaller-instance bounds used for these cuts did **not** assume positive singletons.
4. Floating-point optimization only suggested multipliers. For cuts \(Az\le b\), an integer vector \(y\ge0\), and \(B=2^{20}\), the checked upper bound on the integral objective was
   \[
   c^\mathsf Tz\ \le\
   \left\lfloor
   \frac{b^\mathsf Ty+8\lVert Bc-A^\mathsf Ty\rVert_1}{B}
   \right\rfloor ,
   \]
   since \(|z_u|\le8\). The code checked the integer product sizes before using fixed-width dot products. The extra rounding to an even integer for the unweighted objective is valid: write \(s_1,s_3\) for the sums of coefficients of sizes one and three. The all-plus odd value gives \(s_1+s_3=0\bmod8\). Comparing it with each one-flip value and summing gives \(s_1+3s_3=0\bmod4\). Hence \(s_1\) is even.
5. The final integer projection used orbit totals \(b_u=\sum_{S\text{ of type }u}a_S\). On layer \(t\), the **sum**, not the mean, of \(O\) is \(\sum_u b_u\prod_j K_{t_j}(u_j;m_j)\). It is divisible by eight and has absolute value at most eight times the layer size. On class-constant inputs the odd values are ternary; their Walsh transform fixes the total in each orbit-parity group. Finally, for an orbit of size \(N\), write \(|b_u|/g=Nq+h\), \(0\le h<N\). Its minimum possible squared-norm expenditure is \(g^2(Nq^2+h(2q+1))\), by distributing the total as evenly as possible. Turn 5 enumerated the remaining integer totals subject to these necessary constraints. A surviving total was **not** treated as a realizable spectrum.

### Closing the five survivors

**Seven equal weights, \(D=3r^2\).** The gate has degree at most three. Write \(L=\sum_i\widehat f(\{i\})\) and \(T=\sum_{|S|=3}\widehat f(S)\). On the layers with one and two negative bits, the respective means of the odd part of \(f\) are
\[
\frac{5L+T}{7},\qquad \frac{3L-T}{7}.
\]
Indeed, for a mask of size \(s\) the mean character on these layers is respectively \((7-2s)/7\) and \(((7-2s)^2-7)/42\). Both odd-part means are at most one, so adding gives \(L\le7/4\).

Equality is impossible. It would force both layer means to equal one and \(T=-7/4\). The odd part would then equal one **at every point** of both layers, so the even part would vanish there. Its layer mean has the form
\[
b_0+b_2\frac{(7-2k)^2-7}{42},
\]
because its only possible Fourier sizes are zero and two. Vanishing at \(k=1,2\) gives \(b_0=b_2=0\). Thus at the all-plus input the even part is zero, and the odd part is \(L+T=0\), contradicting Booleanity. Cubic granularity now gives \(L\le3/2<\sqrt3\). This closes all three rescalings.

**Multiplicities \((2,10,1)\) and \((2,10,2)\), \(D=27\).** Let \(M\) be the ten weight-three bits, and choose a weight-four bit \(z\). Every allowed mask containing three members of \(M\) is exactly that triple. Every allowed mask meeting both \(z\) and \(M\) is exactly a pair. Consequently, with \(y\) the bits outside \(M\cup\{z\}\), the discrete derivative of \(F=8f\) in \(z\) is
\[
D_zF=b(y)+\sum_{i\in M}c_iX_i\ \in\ \{-8,0,8\}.
\]
Its mean is the positive singleton \(a_{\{z\}}\), so \(b(y)\ne0\) for some \(y\). There is at most one nonzero \(c_i\): two nonzero coefficients would give at least three distinct values for that \(y\); these would have to be \(-8,0,8\), whose midpoint is zero, whereas the range is symmetric about \(b(y)\ne0\).

Fix such a \(y\) and, if present, the one partner bit so the derivative is nonzero. On this fiber \(F=zD_zF\), since the two Boolean-scaled values with nonzero half-difference are opposites. Thus \(F\) is independent of every remaining \(M\)-bit on this fiber. Every triple coefficient on the remaining \(M\)-bits vanishes **globally**: no strict superset of such a triple is allowed, so restriction could not have changed its coefficient.

It follows that on **every** fiber fixing the outside bits and the possible partner, the remaining function has degree at most two. Its odd part is linear and bounded by eight, so evaluating at all-plus bounds its signed singleton sum by eight. Averaging over the fixed bits gives the same bound on the original singleton sum over the remaining \(M\)-bits. But there are at least nine such bits, each with a positive integral \(a_{\{i\}}\), a contradiction.

### Lean-checked result

For an integer spectrum \(a\), the checked lemmas `eight_iff` and `cube_mod_iff_residues` together say exactly
\[
(\forall x,\ F(x)\in\{-8,8\})
\quad\Longleftrightarrow\quad
\operatorname{residues}(a)\ \land\ \sum_S a_S^2\le64.
\]
No degree assumption is needed for this equivalence; a search ideal is imposed simply by setting coefficients outside it to zero. `coeff_dot` recovers the prescribed coefficients, with the normalization \(2^n\). Here is the Lean text from the two successful runs, with their common definitions written once:

```lean
namespace QuarticSV

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def bitWeight (s : Finset ι) (i : ι) (b : Bool) : ℤ :=
  if i ∈ s then (if b then -1 else 1) else 1

def wal (s : Finset ι) (x : Cube ι) : ℤ :=
  ∏ i, bitWeight s i (x i)

def synth (a : Finset ι → ℤ) (x : Cube ι) : ℤ :=
  ∑ s, a s * wal s x

theorem orthog (s t : Finset ι) :
    ∑ x : Cube ι, wal s x * wal t x =
      if s = t then (2 : ℤ) ^ Fintype.card ι else 0 := by
  classical
  have hc (i : ι) :
      ∑ b : Bool, bitWeight s i b * bitWeight t i b =
        if (i ∈ s ↔ i ∈ t) then 2 else 0 := by
    by_cases h : i ∈ s <;> by_cases k : i ∈ t <;>
      simp [Fintype.sum_bool, bitWeight, h, k]
  calc
    _ = ∑ x : Cube ι, ∏ i, (bitWeight s i (x i) * bitWeight t i (x i)) := by
      simp only [wal, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ b : Bool, bitWeight s i b * bitWeight t i b := by
      rw [Fintype.prod_sum]
    _ = _ := by
      simp only [hc]
      split_ifs with h
      · subst t
        simp
      · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
          by_contra! hh
          exact h (Finset.ext hh)
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem coeff_dot (a : Finset ι → ℤ) (t : Finset ι) :
    ∑ x, synth a x * wal t x = (2 : ℤ) ^ Fintype.card ι * a t := by
  classical
  simp only [synth, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, orthog]
  simp [mul_ite, mul_comm]

theorem parseval (a : Finset ι → ℤ) :
    ∑ x, (synth a x)^2 = (2 : ℤ)^Fintype.card ι * ∑ s, (a s)^2 := by
  classical
  calc
    _ = ∑ x, ∑ s, a s * (synth a x * wal s x) := by
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = (∑ s, a s * wal s x) * synth a x := by rw [← synth, pow_two]
        _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s _
          ring
    _ = ∑ s, a s * ((2 : ℤ)^Fintype.card ι * a s) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, coeff_dot]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring

theorem eight_iff (a : Finset ι → ℤ) :
    (∀ x, synth a x = -8 ∨ synth a x = 8) ↔
      (∀ x, (16 : ℤ) ∣ synth a x - 8) ∧ (∑ s, (a s)^2) ≤ 64 := by
  classical
  have card64 : (∑ _x : Cube ι, (64 : ℤ)) = (2 : ℤ)^Fintype.card ι * 64 := by
    simp [Cube, Fintype.card_pi]
  constructor
  · intro hb
    constructor
    · intro x
      rcases hb x with h | h <;> rw [h] <;> decide
    · have he : (∑ x, (synth a x)^2) = ∑ _x : Cube ι, (64 : ℤ) := by
        apply Finset.sum_congr rfl
        intro x _
        rcases hb x with h | h <;> rw [h] <;> decide
      rw [parseval, card64] at he
      by_contra! bad
      exact (mul_lt_mul_of_pos_left bad (show 0 < (2 : ℤ)^Fintype.card ι by positivity)).ne
        he.symm
  · rintro ⟨hm, hn⟩
    have low (x : Cube ι) : 64 ≤ (synth a x)^2 := by
      obtain ⟨k, hk⟩ := hm x
      rcases le_or_gt 0 k with h | h
      · have : 8 ≤ synth a x := by omega
        nlinarith only [this, sq_nonneg (synth a x - 8)]
      · have : synth a x ≤ -8 := by omega
        nlinarith only [this, sq_nonneg (synth a x + 8)]
    have ht : (∑ x, (synth a x)^2) ≤ ∑ _x : Cube ι, (64 : ℤ) := by
      rw [parseval, card64]
      exact mul_le_mul_of_nonneg_left hn (by positivity)
    intro x
    have hx : (synth a x)^2 = 64 := by
      by_contra bad
      exact (not_lt_of_ge ht) (Finset.sum_lt_sum (fun y _ => low y)
        ⟨x, Finset.mem_univ x, lt_of_le_of_ne (low x) (Ne.symm bad)⟩)
    have hz : (synth a x + 8) * (synth a x - 8) = 0 := by nlinarith only [hx]
    rcases mul_eq_zero.mp hz with h | h
    · left; omega
    · right; omega

def point (u : Finset ι) : Cube ι := fun i => decide (i ∈ u)

def upperSum (a : Finset ι → ℤ) (t : Finset ι) : ℤ :=
  ∑ s, if t ⊆ s then a s else 0

def defect (a : Finset ι → ℤ) (t : Finset ι) : ℤ :=
  (-2 : ℤ)^t.card * upperSum a t - (if t = ∅ then 8 else 0)

def residues (a : Finset ι → ℤ) : Prop :=
  (16 : ℤ) ∣ (upperSum a ∅ - 8) ∧
  ∀ t : Finset ι, 1 ≤ t.card → t.card ≤ 3 →
    (2 : ℤ)^(4-t.card) ∣ upperSum a t

theorem wal_point (s u : Finset ι) :
    wal s (point u) =
      ∑ t ∈ u.powerset, if t ⊆ s then (-2 : ℤ)^t.card else 0 := by
  classical
  calc
    _ = ∏ i ∈ u, bitWeight s i (point u i) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ u)
      intro i _ hi
      simp [bitWeight, point, hi]
    _ = ∏ i ∈ u, (1 + (if i ∈ s then (-2 : ℤ) else 0)) := by
      apply Finset.prod_congr rfl
      intro i hi
      by_cases h : i ∈ s <;> norm_num [bitWeight, point, h, hi]
    _ = _ := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t ⊆ s
      · rw [if_pos ht]
        calc
          _ = ∏ _i ∈ t, (-2 : ℤ) := by
            apply Finset.prod_congr rfl
            intro i hi
            exact if_pos (ht hi)
          _ = _ := by simp
      · rw [if_neg ht]
        obtain ⟨i, hi, his⟩ : ∃ i ∈ t, i ∉ s := by
          by_contra! hall
          exact ht (by intro i hi; exact hall i hi)
        exact Finset.prod_eq_zero hi (if_neg his)

theorem synth_point (a : Finset ι → ℤ) (u : Finset ι) :
    synth a (point u) = ∑ t ∈ u.powerset, (-2 : ℤ)^t.card * upperSum a t := by
  classical
  simp only [synth, wal_point, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [upperSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : t ⊆ s <;> simp [h, mul_comm]

theorem shifted (a : Finset ι → ℤ) (u : Finset ι) :
    synth a (point u) - 8 = ∑ t ∈ u.powerset, defect a t := by
  classical
  simp [defect, Finset.sum_sub_distrib, synth_point]

theorem cube_mod_iff_defect (a : Finset ι → ℤ) :
    (∀ x, (16 : ℤ) ∣ synth a x - 8) ↔
      ∀ t, (16 : ℤ) ∣ defect a t := by
  classical
  constructor
  · intro h u
    induction u using Finset.strongInductionOn
    rename_i u ih
    have hu : u ∈ u.powerset := Finset.mem_powerset.mpr (by rfl)
    have he : (16 : ℤ) ∣ ∑ t ∈ u.powerset.erase u, defect a t := by
      apply Finset.dvd_sum
      intro t ht
      obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp ht
      exact ih t (lt_of_le_of_ne (Finset.mem_powerset.mp hsub) hne)
    have hh := h (point u)
    rw [shifted, ← Finset.sum_erase_add u.powerset (defect a) hu] at hh
    simpa using dvd_sub hh he
  · intro h x
    let u : Finset ι := Finset.univ.filter (fun i => x i = true)
    have hx : point u = x := by
      funext i
      cases hi : x i <;> simp [point, u, hi]
    rw [← hx, shifted]
    exact Finset.dvd_sum fun t _ => h t

theorem small_mask (a : Finset ι → ℤ) (t : Finset ι)
    (lo : 1 ≤ t.card) (hi : t.card ≤ 3) :
    (16 : ℤ) ∣ defect a t ↔ (2 : ℤ)^(4-t.card) ∣ upperSum a t := by
  have ht : t ≠ ∅ := by
    intro h
    subst t
    simp at lo
  simp only [defect, if_neg ht, sub_zero]
  have hc : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hc with h | h | h <;> norm_num [h] <;> omega

theorem cube_mod_iff_residues (a : Finset ι → ℤ) :
    (∀ x, (16 : ℤ) ∣ synth a x - 8) ↔ residues a := by
  classical
  rw [cube_mod_iff_defect]
  constructor
  · intro h
    exact ⟨by simpa [defect] using h ∅,
      fun t lo hi => (small_mask a t lo hi).mp (h t)⟩
  · rintro ⟨h0, hs⟩ t
    by_cases ht : t = ∅
    · subst t
      simpa [defect] using h0
    have lo : 1 ≤ t.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
    by_cases hi : t.card ≤ 3
    · exact (small_mask a t lo hi).mpr (hs t lo hi)
    have hp : (16 : ℤ) ∣ (-2 : ℤ)^t.card := by
      refine ⟨(-2 : ℤ)^(t.card-4), ?_⟩
      calc
        _ = (-2 : ℤ)^(4+(t.card-4)) := by congr 1 <;> omega
        _ = _ := by rw [pow_add]; norm_num
    simpa only [defect, if_neg ht, sub_zero] using
      (dvd_mul_of_dvd_left hp (upperSum a t))

end QuarticSV
```

The fixed-weight search cannot yield a witness in the range examined. The short-vector criterion remains applicable to other weight ratios, but neither the criterion nor these finite exclusions give a uniform bound for arbitrary Boolean spectra.
