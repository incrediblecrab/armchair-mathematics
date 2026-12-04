REPORT:
**No five-input Boolean gate of degree at most three gives strict delayed amplification at an interior diagonal fixed point.** The exact maximum of the proposed weighted objective over this catalog is **1**: the computation gives the upper bound, and a dictator attains it. This excludes the specified line of attack, including identity-diagonal gates. It does **not** prove `answer_P` or `answer_notP`.

**Exact search.** Write \(h\) for the multilinear extension of the gate’s minus indicator. Splitting on the fifth input gives two four-input tables. The combined table has degree at most three exactly when both quartic coefficients vanish and the four cubic coefficients agree between the halves: a disagreement creates a quartic involving the fifth input. Matching the halves under these conditions yielded **807,980 labelled tables**, or **7,576 orbits** under input permutations. No input reflections were quotiented out, since they can change the biased diagonal.

For each representative the computation formed \(F(p)=h(p,\ldots,p)-p\), the five quadratics \(g_i(p)=\partial_i h(p,\ldots,p)\), and the inclusion-maximal nonempty supported sets \(H\). These maximal sets are the same in the bit-monomial and Fourier bases: substituting \(x_i=(1-\chi_i)/2\) expands a monomial only onto subsets, with a nonzero coefficient on the monomial’s own set. It therefore suffices to impose the squared-weight constraints on \(H\).

| Diagonal | Exact result |
|---|---:|
| Identically fixed | 128 orbits: 10 excluded by Bessel, 118 by Bernstein certificates over the whole interval |
| Nonidentity, no interior fixed point | 1,104 orbits |
| Nonidentity, with interior fixed points | 6,344 orbits, comprising 6,346 distinct orbit–root pairs; all excluded |

The certificates bound \(\sum_i |g_i(p)|u_i\) for **every** feasible \(u\), not merely for numerically optimized weights:

1. At a fixed point, independent Bernoulli-\(p\) inputs and the Boolean output \(Y\) all have variance \(t=p(1-p)>0\). Since \(\operatorname{Cov}(Y,X_i)=t g_i(p)\), Bessel applied to the orthonormal variables \((X_i-p)/\sqrt t\) gives \(\sum_i g_i(p)^2\le1\). If one supported set contains all active derivatives, Cauchy–Schwarz finishes.
2. Otherwise, take a probability distribution \(\lambda\) on maximal supports and set \(m_i=\sum_{S\ni i}\lambda_S\). Feasibility implies \(\sum_i m_i u_i^2\le1\). Thus a vector \(v\) is certified if \(m_i>0\) on its nonzero coordinates and \(\sum_{i:v_i\ne0}v_i^2/m_i\le1\). The simpler test \(\sum_i|v_i|\le1\) also suffices, since every contributing coordinate has \(u_i\le1\).
3. Rational roots were tested exactly. For irrational roots the computation isolated them in rational intervals. On each interval the quadratic vector \(g(p)\) is a convex combination of its three Bernstein control vectors. Certifying each control vector suffices because \(v\mapsto\sum_i|v_i|u_i\) is convex for each feasible \(u\). The same test on subdivided intervals covers identity diagonals without treating their fixed points as isolated roots.

Of the 6,346 isolated-root cases, 910 used Bessel, 4,677 the simple test, 661 uniform support mixtures, 96 a combination of the simple and uniform tests across control vectors, and two nonuniform mixtures of denominator four. **Zero cases remained unresolved** in the exact root-isolation run. This catalog exclusion is an exact Python computation, not a Lean theorem.

**What failed in the independent check.** The separate attempt to avoid algebraic root isolation stopped at gate `0xff005f5f`. Its subdivision limit was too coarse, not its fixed-point bound. Here \(p^2+p=1\), the maximal support masks are \(21,24\), and the derivative vector at the root is \((-p(1-p),0,-p(1-p),p,0)\). Giving each support mass \(1/2\) yields the exact squared bound
\[
4p^2(1-p)^2+2p^2=39-17\sqrt5<1,
\]
where the strict inequality follows from \(38^2=1444<1445=17^2\cdot5\). At the nearby subdivision endpoint \(5/8\), the same certificate instead gives \(4101/4096>1\). Thus the failed interval assertion does not contradict the completed root-isolation run.

**Transfer lemmas.** The Lean block below compiled without `sorry`. It proves that at every dyadic minus-bias \(q\) there is a fair-input Boolean seed whose designated singleton coefficient is exactly \(2\min(q,1-q)\), with positive orientation. The proof fills the designated `true` half first; the ordering within each half is immaterial, so it also gives the lexicographic seed calculation. It further proves that reflecting fair leaves preserves the mean and multiplies each Fourier coefficient by the mask character. On paper, the claimed seed-bit budget follows because each coordinate derivative of a minus-probability map is a difference of conditional probabilities and has magnitude at most one. A five-input gate therefore multiplies the maximum child bias error by at most five. Through at most \(k\) gates along a path, \(m\)-bit dyadic rounding gives error at most \(5^k2^{-m}\), so \(m=O(k)\) suffices for fixed accuracy. The bit-budget observation is not part of the Lean block.

```lean
private noncomputable def delayIndex (n : ℕ) :
    Cube (Fin (n+1)) ≃ Bool × Fin (2^n) := by
  let e : Cube (Fin (n+1)) ≃ Bool × Cube (Fin n) :=
    { toFun := fun x => (x 0, fun i => x i.succ)
      invFun := fun z => Fin.cons z.1 z.2
      left_inv := by
        intro x
        funext j
        refine Fin.cases ?_ (fun i => ?_) j <;> rfl
      right_inv := by intro z; cases z; rfl }
  let t : Cube (Fin n) ≃ Fin (2^n) :=
    Fintype.equivOfCardEq (by simp [Cube])
  exact e.trans ((Equiv.refl Bool).prodCongr t)

private theorem delayIndex_bit (n : ℕ) (x : Cube (Fin (n+1))) :
    (delayIndex n x).1 = x 0 := rfl

private theorem delay_count (m a : ℕ) :
    (∑ j : Fin m, if j.val < a then (-1 : ℝ) else 1) =
      (m : ℝ) - 2*(min m a : ℕ) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    cases a with
    | zero => simp
    | succ a =>
      have he : min m.succ a.succ = (min m a).succ := by omega
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ite_true, Fin.val_succ,
        Nat.succ_lt_succ_iff, ih, he, Nat.cast_succ]
      ring

private def delayVal (m a : ℕ) (z : Bool × Fin m) : ℝ :=
  if z.2.val < (if z.1 then a else a-m) then -1 else 1

private theorem delay_sums (m a : ℕ) (ha : a ≤ 2*m) :
    (∑ z : Bool × Fin m, delayVal m a z) = 2*(m:ℝ) - 2*a ∧
    (∑ z : Bool × Fin m, delayVal m a z * sign z.1) =
      2*(min a (2*m-a) : ℕ) := by
  have h (b : Bool) : (∑ j : Fin m, delayVal m a (b,j)) =
      (m : ℝ) - 2*(min m (if b then a else a-m) : ℕ) := by
    exact delay_count m (if b then a else a-m)
  have hs (b : Bool) : (∑ j : Fin m, delayVal m a (b,j) * sign b) =
      ((m : ℝ) - 2*(min m (if b then a else a-m) : ℕ)) * sign b := by
    rw [← Finset.sum_mul, h]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, h, hs]
  by_cases ham : a ≤ m
  · have hmin : min a (2*m-a) = a := min_eq_left (by omega)
    constructor <;> simp [sign, hmin, min_eq_right ham, Nat.sub_eq_zero_of_le ham] <;> ring
  · have hmin : min a (2*m-a) = 2*m-a := min_eq_right (by omega)
    have hma : m ≤ a := by omega
    have hrem : a-m ≤ m := by omega
    constructor <;> simp [sign, hmin, min_eq_left hma, min_eq_right hrem,
      Nat.cast_sub hma, Nat.cast_sub ha] <;> ring

private theorem delay_seed_at {n m : ℕ} (hm : 0 < m) (a : ℕ) (ha : a ≤ 2*m)
    (e : Cube (Fin (n+1)) ≃ Bool × Fin m) (he : ∀ x, (e x).1 = x 0) :
    let f := fun x => delayVal m a (e x)
    let q : ℝ := a / (2*(m:ℝ))
    IsBoolean f ∧ average f = 1-2*q ∧ fourierCoeff f {0} = 2*min q (1-q) := by
  let f := fun x => delayVal m a (e x)
  change IsBoolean f ∧ average f = 1-2*((a:ℝ)/(2*(m:ℝ))) ∧
    fourierCoeff f {0} = 2*min ((a:ℝ)/(2*(m:ℝ))) (1-(a:ℝ)/(2*(m:ℝ)))
  have hcN : Fintype.card (Cube (Fin (n+1))) = 2*m := by
    simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using
      Fintype.card_congr e
  have hc : (Fintype.card (Cube (Fin (n+1))) : ℝ) = 2*(m:ℝ) := by
    exact_mod_cast hcN
  obtain ⟨h₀,h₁⟩ := delay_sums m a ha
  have hsum : (∑ x, f x) = 2*(m:ℝ) - 2*a :=
    (e.sum_comp (delayVal m a)).trans h₀
  have hcorr : (∑ x, f x * character ({0} : Finset (Fin (n+1))) x) =
      2*(min a (2*m-a) : ℕ) := by
    simpa only [f, character, Finset.prod_singleton, he] using
      ((e.sum_comp (fun z => delayVal m a z * sign z.1)).trans h₁)
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd : 0 < 2*(m:ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases hx : (e x).2.val < (if (e x).1 then a else a-m)
    · exact Or.inl (if_pos hx)
    · exact Or.inr (if_neg hx)
  · rw [average, hc, hsum]
    field_simp [hmr.ne'] <;> ring
  · rw [coeffAvg (inferInstance : Fintype (Cube (Fin (n+1)))), average, hc, hcorr]
    have hrem : ((2*m-a : ℕ):ℝ)/(2*(m:ℝ)) = 1-(a:ℝ)/(2*(m:ℝ)) := by
      rw [Nat.cast_sub ha, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hmr.ne'] <;> ring
    rw [← hrem]
    rcases le_total a (2*m-a) with h | h
    · have h' : (a:ℝ) ≤ ((2*m-a : ℕ):ℝ) := by exact_mod_cast h
      rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h' hd.le)]
      ring
    · have h' : ((2*m-a : ℕ):ℝ) ≤ (a:ℝ) := by exact_mod_cast h
      rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h' hd.le)]
      ring

theorem delay_dyadic_seed (n a : ℕ) (ha : a ≤ 2 * 2^n) :
    let q : ℝ := a / (2*((2^n : ℕ):ℝ))
    ∃ f : Cube (Fin (n+1)) → ℝ, IsBoolean f ∧
      average f = 1-2*q ∧ fourierCoeff f {0} = 2*min q (1-q) := by
  exact ⟨_, delay_seed_at (by positivity : 0 < (2:ℕ)^n) a ha
    (delayIndex n) (delayIndex_bit n)⟩

private def delayReflect {ι : Type*} (mask : Cube ι) : Cube ι ≃ Cube ι := by
  let g (x : Cube ι) (i : ι) := if mask i then !(x i) else x i
  have inv (x : Cube ι) : g (g x) = x := by
    funext i
    cases h : mask i <;> simp [g, h]
  exact ⟨g, g, inv, inv⟩

private theorem delay_reflect_char {ι : Type*} (mask x : Cube ι) (s : Finset ι) :
    character s x = character s mask * character s (delayReflect mask x) := by
  unfold character
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases h : mask i <;> cases b : x i <;> norm_num [delayReflect, sign, h, b]

private theorem delay_reflect_laws {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (mask : Cube ι) :
    average (fun x => f (delayReflect mask x)) = average f ∧
    ∀ s : Finset ι, fourierCoeff (fun x => f (delayReflect mask x)) s =
      character s mask * fourierCoeff f s := by
  let e := delayReflect mask
  constructor
  · unfold average
    rw [(delayReflect mask).sum_comp f]
  · intro s
    let G (x : Cube ι) := f x * character s x
    have pt (x : Cube ι) :
        f (e x) * character s x = character s mask * G (e x) :=
      calc
        _ = f (e x) * (character s mask * character s (e x)) :=
          congrArg (f (e x) * ·) (delay_reflect_char mask x s)
        _ = _ := by dsimp only [G]; ring
    simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average]
    change _ * (∑ x, f (e x) * character s x) = character s mask * (_ * ∑ x, G x)
    simp_rw [pt]
    rw [← Finset.mul_sum, e.sum_comp G]
    ring
```
