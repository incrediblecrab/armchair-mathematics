import Mathlib

/-!
# A set of `p` points of `F_p³` in no affine plane determines at least `p + 2` directions

Mattheus's Conjecture 6.2.7 (thesis, Vrije Universiteit Brussel, 2022), as cited in
arXiv:2611.11414v1 (page 2) and in arXiv:2601.09910v1 (Conjecture 7.2), asks for at least
`p + 1` directions. This file proves `p + 2` (`MattheusDirections.directions_ge_p_add_two`) and
derives `p + 1` from it (`MattheusDirections.mattheus_conjecture`).

Proof outline (the argument of Section 7 of arXiv:2611.11414v1 applied to the product of direction
forms). Let `r` be the first index with `M_r = ∑_{s ∈ A} (s·X)^r ≠ 0`; then `1 ≤ r ≤ p − 2`
(`exists_moment`). If `A` determined at most `p + 1` directions, let `G` be the product of one
linear form per direction. `M_r G` vanishes on `F_p³` (`vanish`), so `M_r G = ∑ X_i^p V_i` with
`∑ X_i V_i = 0` (`weak_form`), hence `M_r G = det(X^[p], X, W)` with `W` homogeneous of degree at
most `r` (`koszul`, `det_form`). Every direction form `v·X` divides `v·W` (`plane_dvd`), so the
values `s·W` are interpolated at the nodes `s·X` by a polynomial with polynomial coefficients
(`interp`), and the vanishing of the moments below `r` forces `W = qX` (`radial`), so the
determinant is zero, a contradiction.
-/

open MvPolynomial Finset

noncomputable section

namespace MattheusDirections

variable {p : ℕ} [Fact p.Prime]

/-- `v·W = ∑ v_i W_i` for a vector `W` of polynomials and a point `v` of `F_p³`. -/
def dotW (W : Fin 3 → MvPolynomial (Fin 3) (ZMod p)) (v : Fin 3 → ZMod p) :
    MvPolynomial (Fin 3) (ZMod p) := ∑ i, C (v i) * W i

/-- The linear form `v·X`. -/
def lin (v : Fin 3 → ZMod p) : MvPolynomial (Fin 3) (ZMod p) := dotW (fun i => X i) v

/-- The power sum `M_j = ∑_{s ∈ A} (s·X)^j`. -/
def mom (A : Finset (Fin 3 → ZMod p)) (j : ℕ) : MvPolynomial (Fin 3) (ZMod p) :=
  ∑ s ∈ A, lin s ^ j

/-- `det(X^[p], X, W)`, written out. -/
def detF (p : ℕ) (W : Fin 3 → MvPolynomial (Fin 3) (ZMod p)) : MvPolynomial (Fin 3) (ZMod p) :=
  X 0 ^ p * (X 1 * W 2 - X 2 * W 1) + X 1 ^ p * (X 2 * W 0 - X 0 * W 2)
    + X 2 ^ p * (X 0 * W 1 - X 1 * W 0)

theorem dotW_sub (W : Fin 3 → MvPolynomial (Fin 3) (ZMod p)) (a b : Fin 3 → ZMod p) :
    dotW W (a - b) = dotW W a - dotW W b := by
  simp [dotW, sub_mul, Finset.sum_sub_distrib]

theorem dotW_smul (W : Fin 3 → MvPolynomial (Fin 3) (ZMod p)) (c : ZMod p) (a : Fin 3 → ZMod p) :
    dotW W (c • a) = C c * dotW W a := by
  simp [dotW, Finset.mul_sum, mul_assoc]

theorem lin_sub (a b : Fin 3 → ZMod p) : lin (a - b) = lin a - lin b := dotW_sub _ a b

theorem lin_smul (c : ZMod p) (a : Fin 3 → ZMod p) : lin (c • a) = C c * lin a := dotW_smul _ c a

theorem lin_eq (v : Fin 3 → ZMod p) :
    lin v = C (v 0) * X 0 + C (v 1) * X 1 + C (v 2) * X 2 := by
  simp [lin, dotW, Fin.sum_univ_three]

theorem dotW_eq (W : Fin 3 → MvPolynomial (Fin 3) (ZMod p)) (v : Fin 3 → ZMod p) :
    dotW W v = C (v 0) * W 0 + C (v 1) * W 1 + C (v 2) * W 2 := by
  simp [dotW, Fin.sum_univ_three]

theorem eval_lin (u s : Fin 3 → ZMod p) : eval u (lin s) = ∑ i, s i * u i := by
  simp [lin, dotW]

theorem coeff_lin (v : Fin 3 → ZMod p) (i : Fin 3) :
    (lin v).coeff (Finsupp.single i 1) = v i := by
  classical
  simp only [lin, dotW, coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]
  simp

theorem lin_injective :
    Function.Injective (lin : (Fin 3 → ZMod p) → MvPolynomial (Fin 3) (ZMod p)) := by
  intro a b h
  funext i
  have := congrArg (fun q : MvPolynomial (Fin 3) (ZMod p) => q.coeff (Finsupp.single i 1)) h
  simpa [coeff_lin] using this

theorem lin_zero : lin (0 : Fin 3 → ZMod p) = 0 := by simp [lin, dotW]

theorem lin_ne_zero {v : Fin 3 → ZMod p} (hv : v ≠ 0) : lin v ≠ 0 := fun h =>
  hv (lin_injective (h.trans lin_zero.symm))

theorem lin_isHomogeneous (v : Fin 3 → ZMod p) : (lin v).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (v i) i

/-! ### Linear forms: primality, coprimality, and divisibility on a plane -/

theorem lin_irreducible {v : Fin 3 → ZMod p} (hv : v ≠ 0) : Irreducible (lin v) := by
  apply irreducible_of_totalDegree_eq_one ((lin_isHomogeneous v).totalDegree (lin_ne_zero hv))
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hv (funext hcon)
  have h1 := hx (Finsupp.single i 1)
  rw [coeff_lin] at h1
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hi (zero_dvd_iff.mp h1)
  exact isUnit_iff_ne_zero.mpr hx0

theorem lin_prime {v : Fin 3 → ZMod p} (hv : v ≠ 0) : Prime (lin v) :=
  (lin_irreducible hv).prime

theorem lin_isRelPrime {a b : Fin 3 → ZMod p} (ha : a ≠ 0) (h : ∀ c : ZMod p, b ≠ c • a) :
    IsRelPrime (lin a) (lin b) := by
  rw [(lin_irreducible ha).isRelPrime_iff_not_dvd]
  rintro ⟨g, hg⟩
  have hb : b ≠ 0 := by
    intro hb0
    exact h 0 (by rw [hb0, zero_smul])
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact lin_ne_zero hb hg
  have hdeg := totalDegree_mul_of_isDomain (lin_ne_zero ha) hg0
  rw [← hg, (lin_isHomogeneous b).totalDegree (lin_ne_zero hb),
    (lin_isHomogeneous a).totalDegree (lin_ne_zero ha)] at hdeg
  have hg1 : g.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at hg1
  refine h (g.coeff 0) (lin_injective ?_)
  rw [lin_smul, hg, mul_comm]
  exact congrArg (fun t => t * lin a) hg1

theorem frob_lin (v : Fin 3 → ZMod p) :
    C (v 0) * X 0 ^ p + C (v 1) * X 1 ^ p + C (v 2) * X 2 ^ p = (lin v) ^ p := by
  rw [lin_eq, add_pow_char, add_pow_char, mul_pow, mul_pow, mul_pow, ← C_pow, ← C_pow, ← C_pow,
    ZMod.pow_card, ZMod.pow_card, ZMod.pow_card]

theorem not_dvd_aux (v : Fin 3 → ZMod p) (k i j : Fin 3) (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j)
    (hk : v k ≠ 0) (hL : lin v = C (v k) * X k + C (v i) * X i + C (v j) * X j) :
    ¬ lin v ∣ X i ^ p * X j - X j ^ p * X i := by
  rintro ⟨g, hg⟩
  let f : Fin 3 → Polynomial (ZMod p) := fun m =>
    if m = k then Polynomial.C (-(v k)⁻¹) * (Polynomial.C (v i) * Polynomial.X + Polynomial.C (v j))
    else if m = i then Polynomial.X else 1
  have fk : f k = Polynomial.C (-(v k)⁻¹) *
      (Polynomial.C (v i) * Polynomial.X + Polynomial.C (v j)) := by simp [f]
  have fi : f i = Polynomial.X := by simp [f, hki.symm]
  have fj : f j = 1 := by simp [f, hkj.symm, hij.symm]
  have hc : Polynomial.C (v k) * Polynomial.C (-(v k)⁻¹) = -1 := by
    rw [← Polynomial.C_mul, mul_neg, mul_inv_cancel₀ hk, Polynomial.C_neg, Polynomial.C_1]
  have h1 : aeval f (lin v) = 0 := by
    rw [hL]
    simp only [map_add, map_mul, aeval_X, aeval_C, Polynomial.algebraMap_eq, fk, fi, fj]
    linear_combination (Polynomial.C (v i) * Polynomial.X + Polynomial.C (v j)) * hc
  have h2 := congrArg (aeval f) hg
  simp only [map_sub, map_mul, map_pow, aeval_X, fi, fj, h1, zero_mul, one_pow, mul_one,
    one_mul] at h2
  exact Polynomial.X_pow_sub_X_ne_zero (Fact.out : p.Prime).one_lt h2

theorem plane_dvd (W : Fin 3 → MvPolynomial (Fin 3) (ZMod p)) {v : Fin 3 → ZMod p} (hv : v ≠ 0)
    (h : lin v ∣ detF p W) : lin v ∣ dotW W v := by
  have hpr := lin_prime hv
  have hLp : lin v ∣ C (v 0) * X 0 ^ p + C (v 1) * X 1 ^ p + C (v 2) * X 2 ^ p := by
    rw [frob_lin]
    exact dvd_pow_self _ (Fact.out : p.Prime).ne_zero
  have key : ∀ D : MvPolynomial (Fin 3) (ZMod p), lin v ∣ dotW W v * D → ¬ lin v ∣ D →
      lin v ∣ dotW W v := fun D h1 h2 => (hpr.dvd_or_dvd h1).resolve_right h2
  have h3 : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra hcon
    simp only [not_or, not_not] at hcon
    apply hv
    funext i
    fin_cases i
    · exact hcon.1
    · exact hcon.2.1
    · exact hcon.2.2
  rcases h3 with hk | hk | hk
  · refine key (X 1 ^ p * X 2 - X 2 ^ p * X 1) ?_
      (not_dvd_aux v 0 1 2 (by decide) (by decide) (by decide) hk (by rw [lin_eq]))
    have e : dotW W v * (X 1 ^ p * X 2 - X 2 ^ p * X 1) = C (v 0) * detF p W
        - (C (v 0) * X 0 ^ p + C (v 1) * X 1 ^ p + C (v 2) * X 2 ^ p) * (X 1 * W 2 - X 2 * W 1)
        - lin v * (W 1 * X 2 ^ p - W 2 * X 1 ^ p) := by
      rw [lin_eq, dotW_eq, detF]; ring
    rw [e]
    exact dvd_sub (dvd_sub (Dvd.dvd.mul_left h _) (Dvd.dvd.mul_right hLp _)) (dvd_mul_right _ _)
  · refine key (X 2 ^ p * X 0 - X 0 ^ p * X 2) ?_
      (not_dvd_aux v 1 2 0 (by decide) (by decide) (by decide) hk (by rw [lin_eq]; ring))
    have e : dotW W v * (X 2 ^ p * X 0 - X 0 ^ p * X 2) = C (v 1) * detF p W
        - (C (v 0) * X 0 ^ p + C (v 1) * X 1 ^ p + C (v 2) * X 2 ^ p) * (X 2 * W 0 - X 0 * W 2)
        - lin v * (W 2 * X 0 ^ p - W 0 * X 2 ^ p) := by
      rw [lin_eq, dotW_eq, detF]; ring
    rw [e]
    exact dvd_sub (dvd_sub (Dvd.dvd.mul_left h _) (Dvd.dvd.mul_right hLp _)) (dvd_mul_right _ _)
  · refine key (X 0 ^ p * X 1 - X 1 ^ p * X 0) ?_
      (not_dvd_aux v 2 0 1 (by decide) (by decide) (by decide) hk (by rw [lin_eq]; ring))
    have e : dotW W v * (X 0 ^ p * X 1 - X 1 ^ p * X 0) = C (v 2) * detF p W
        - (C (v 0) * X 0 ^ p + C (v 1) * X 1 ^ p + C (v 2) * X 2 ^ p) * (X 0 * W 1 - X 1 * W 0)
        - lin v * (W 0 * X 1 ^ p - W 1 * X 0 ^ p) := by
      rw [lin_eq, dotW_eq, detF]; ring
    rw [e]
    exact dvd_sub (dvd_sub (Dvd.dvd.mul_left h _) (Dvd.dvd.mul_right hLp _)) (dvd_mul_right _ _)

/-! ### The first nonzero moment -/

/-- A nonzero vector orthogonal to a given one, written out. -/
theorem exists_perp (w : Fin 3 → ZMod p) :
    ∃ u : Fin 3 → ZMod p, u ≠ 0 ∧ ∑ i, w i * u i = 0 := by
  by_cases h01 : w 0 = 0 ∧ w 1 = 0
  · refine ⟨![1, 0, 0], ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      simp at h0
    · simp [Fin.sum_univ_three, h01.1]
  · refine ⟨![w 1, -w 0, 0], ?_, ?_⟩
    · intro h
      apply h01
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      exact ⟨h1, h0⟩
    · simp [Fin.sum_univ_three]
      ring

/-- If the power sums of `f` over `A` vanish in degrees `0, …, p - 2`, every fibre of `f` has the
same size modulo `p`. -/
theorem fibre_count_const (A : Finset (Fin 3 → ZMod p)) (f : (Fin 3 → ZMod p) → ZMod p)
    (hf : ∀ j, j + 2 ≤ p → ∑ s ∈ A, f s ^ j = 0) (t : ZMod p) :
    (((A.filter (fun s => f s = t)).card : ℕ) : ZMod p) = - ∑ s ∈ A, f s ^ (p - 1) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hcard0 : ∑ _s ∈ A, (1 : ZMod p) = 0 := by
    have h := hf 0 (by omega)
    simp only [pow_zero] at h
    exact h
  have h1 : ∀ s, (if f s = t then (1 : ZMod p) else 0) = 1 - (f s - t) ^ (p - 1) := by
    intro s
    by_cases h : f s = t
    · have hne : p - 1 ≠ 0 := by omega
      rw [ite_eq_left h, h, sub_self, zero_pow hne, sub_zero]
    · have h' : f s - t ≠ 0 := sub_ne_zero.mpr h
      rw [ite_eq_right h, ZMod.pow_card_sub_one_eq_one h', sub_self]
  have h2 : ∀ s, (f s - t) ^ (p - 1) =
      ∑ m ∈ range (p - 1), f s ^ m * (-t) ^ (p - 1 - m) * ((p - 1).choose m : ZMod p)
        + f s ^ (p - 1) := by
    intro s
    rw [sub_eq_add_neg, add_pow, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
  have h3 : ∑ s ∈ A, ∑ m ∈ range (p - 1),
      f s ^ m * (-t) ^ (p - 1 - m) * ((p - 1).choose m : ZMod p) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    have h0 : ∑ s ∈ A, f s ^ m = 0 := hf m (by omega)
    calc ∑ s ∈ A, f s ^ m * (-t) ^ (p - 1 - m) * ((p - 1).choose m : ZMod p)
        = (∑ s ∈ A, f s ^ m) * ((-t) ^ (p - 1 - m) * ((p - 1).choose m : ZMod p)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ = 0 := by rw [h0, zero_mul]
  have h4 : ∀ s ∈ A, (if f s = t then (1 : ZMod p) else 0) =
      1 - (∑ m ∈ range (p - 1), f s ^ m * (-t) ^ (p - 1 - m) * ((p - 1).choose m : ZMod p)
        + f s ^ (p - 1)) := fun s _ => by rw [h1 s, h2 s]
  rw [Finset.natCast_card_filter, Finset.sum_congr rfl h4, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, h3, hcard0, zero_add, zero_sub]

/-- With those power sums vanishing, a function with one collision on a `p`-set is constant. -/
theorem fibre_const (A : Finset (Fin 3 → ZMod p)) (hcard : A.card = p)
    (f : (Fin 3 → ZMod p) → ZMod p) (hf : ∀ j, j + 2 ≤ p → ∑ s ∈ A, f s ^ j = 0)
    (x y : Fin 3 → ZMod p) (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) (hfxy : f x = f y) :
    ∀ s ∈ A, f s = f x := by
  have hcount := fibre_count_const A f hf
  by_cases hc0 : (- ∑ s ∈ A, f s ^ (p - 1) : ZMod p) = 0
  · have hdvd : p ∣ (A.filter (fun s => f s = f x)).card := by
      rw [← ZMod.natCast_eq_zero_iff, hcount, hc0]
    have hpos : 0 < (A.filter (fun s => f s = f x)).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    have heq : A.filter (fun s => f s = f x) = A := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      rw [hcard]
      exact Nat.le_of_dvd hpos hdvd
    intro s hs
    have hs' : s ∈ A.filter (fun s => f s = f x) := by rw [heq]; exact hs
    exact (Finset.mem_filter.mp hs').2
  · exfalso
    have himg : A.image f = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro t
      have hne : (A.filter (fun s => f s = t)).card ≠ 0 := by
        intro h0
        apply hc0
        rw [← hcount t, h0, Nat.cast_zero]
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      exact Finset.mem_image.mpr ⟨s, (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩
    have hinj : Set.InjOn f A := by
      rw [← Finset.card_image_iff, himg, Finset.card_univ, ZMod.card, hcard]
    exact hxy (hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hfxy)

/-- Some moment `M_r`, `1 ≤ r ≤ p - 2`, is nonzero; the first such `r` has all lower moments zero. -/
theorem exists_moment (A : Finset (Fin 3 → ZMod p)) (hcard : A.card = p)
    (hnp : ∀ u : Fin 3 → ZMod p, u ≠ 0 → ∃ x ∈ A, ∃ y ∈ A, ∑ i, x i * u i ≠ ∑ i, y i * u i) :
    ∃ r, 1 ≤ r ∧ r + 2 ≤ p ∧ mom A r ≠ 0 ∧ ∀ j < r, mom A j = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hm0 : mom A 0 = 0 := by
    simp [mom, hcard]
  by_cases hex : ∃ r, 1 ≤ r ∧ r + 2 ≤ p ∧ mom A r ≠ 0
  · refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1,
      (Nat.find_spec hex).2.2, ?_⟩
    intro j hj
    by_contra hne
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · exact hne (h0 ▸ hm0)
    · have hb := (Nat.find_spec hex).2.1
      exact Nat.find_min hex hj ⟨hpos, by omega, hne⟩
  · exfalso
    have hall : ∀ j, j + 2 ≤ p → mom A j = 0 := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0]; exact hm0
      · by_contra hne
        exact hex ⟨j, hpos, hj, hne⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by rw [hcard]; exact hp.one_lt)
    obtain ⟨u, hu0, huw⟩ := exists_perp (y - x)
    have hf : ∀ j, j + 2 ≤ p → ∑ s ∈ A, (∑ i, s i * u i) ^ j = 0 := by
      intro j hj
      have h := congrArg (eval u) (hall j hj)
      simpa [mom, eval_lin] using h
    have hfxy : ∑ i, x i * u i = ∑ i, y i * u i := by
      have h2 : ∑ i, y i * u i - ∑ i, x i * u i = 0 := by
        rw [← Finset.sum_sub_distrib, ← huw]
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, sub_mul]
      exact (sub_eq_zero.mp h2).symm
    have hconst := fibre_const A hcard (fun s => ∑ i, s i * u i) hf x y hx hy hxy hfxy
    obtain ⟨a, ha, b, hb, hab⟩ := hnp u hu0
    exact hab ((hconst a ha).trans (hconst b hb).symm)

/-! ### Forms of degree `≤ 2p − 1` vanishing on `F_p³` -/

/-- Decomposition used for the weak Frobenius form (for a fixed degree `n`). -/
def Good (n : ℕ) (f : MvPolynomial (Fin 3) (ZMod p)) : Prop :=
  ∃ (Q : Fin 3 → MvPolynomial (Fin 3) (ZMod p)) (Rem : MvPolynomial (Fin 3) (ZMod p)),
    f = ∑ i, X i ^ p * Q i + Rem ∧ Rem ∈ restrictDegree (Fin 3) (ZMod p) (p - 1) ∧
    homogeneousComponent n Rem = Rem ∧
    ∀ i, X i * Q i ∈ restrictDegree (Fin 3) (ZMod p) (p - 1) ∧
      homogeneousComponent n (X i * Q i) = 0

theorem good_zero (n : ℕ) : Good n (0 : MvPolynomial (Fin 3) (ZMod p)) := by
  refine ⟨0, 0, by simp, Submodule.zero_mem _, map_zero _, fun i => ⟨?_, ?_⟩⟩
  · rw [Pi.zero_apply, mul_zero]; exact Submodule.zero_mem _
  · rw [Pi.zero_apply, mul_zero, map_zero]

theorem good_add (n : ℕ) (f g : MvPolynomial (Fin 3) (ZMod p)) (hf : Good n f) (hg : Good n g) :
    Good n (f + g) := by
  obtain ⟨Q, Rem, h1, h2, h3, h4⟩ := hf
  obtain ⟨Q', Rem', h1', h2', h3', h4'⟩ := hg
  refine ⟨Q + Q', Rem + Rem', ?_, Submodule.add_mem _ h2 h2', ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [h1, h1']
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [map_add, h3, h3']
  · rw [Pi.add_apply, mul_add]; exact Submodule.add_mem _ (h4 i).1 (h4' i).1
  · rw [Pi.add_apply, mul_add, map_add, (h4 i).2, (h4' i).2, add_zero]

theorem good_sum (n : ℕ) {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 3) (ZMod p))
    (h : ∀ x ∈ s, Good n (f x)) : Good n (∑ x ∈ s, f x) :=
  Finset.sum_induction f (Good n) (good_add n) (good_zero n) h

theorem two_le_degree (d : Fin 3 →₀ ℕ) (i j : Fin 3) (h : j ≠ i) : d i + d j ≤ d.degree := by
  classical
  rw [Finsupp.degree_eq_sum, ← Finset.add_sum_erase Finset.univ (fun k => d k) (Finset.mem_univ i)]
  exact Nat.add_le_add_left (Finset.single_le_sum_of_canonicallyOrdered (f := fun k => d k)
    (Finset.mem_erase.2 ⟨h, Finset.mem_univ j⟩)) _

theorem good_monomial (n : ℕ) (hn : n + 1 ≤ 2 * p) (d : Fin 3 →₀ ℕ) (hd : d.degree = n)
    (hpure : ∀ i, d ≠ Finsupp.single i n) (c : ZMod p) : Good n (monomial d c) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hsmall : ∀ i, d i ≤ p - 1
  · refine ⟨0, monomial d c, by simp, ?_,
      homogeneousComponent_eq_self (isHomogeneous_monomial c hd), fun i => ⟨?_, ?_⟩⟩
    · rw [mem_restrictDegree]
      intro s hs i
      have hsd : s = d := Finset.mem_singleton.1 (support_monomial_subset hs)
      rw [hsd]; exact hsmall i
    · rw [Pi.zero_apply, mul_zero]; exact Submodule.zero_mem _
    · rw [Pi.zero_apply, mul_zero, map_zero]
  · obtain ⟨i, hi'⟩ := not_forall.1 hsmall
    have hi : p ≤ d i := by omega
    have hle : d i ≤ n := hd ▸ Finsupp.le_degree i d
    have h2 : ∀ j, j ≠ i → d i + d j ≤ n := fun j hj => hd ▸ two_le_degree d i j hj
    have hi2 : d i + 2 ≤ 2 * p := by
      by_contra hcon
      apply hpure i
      ext j
      by_cases hj : j = i
      · rw [hj, Finsupp.single_eq_same]; omega
      · have := h2 j hj
        rw [Finsupp.single_eq_of_ne hj]; omega
    obtain ⟨d', hdd⟩ : ∃ d' : Fin 3 →₀ ℕ, d = d' + Finsupp.single i p := by
      refine ⟨d - Finsupp.single i p, ?_⟩
      ext j
      by_cases hj : j = i
      · rw [hj, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj]; omega
    have hcoord : ∀ j, d j = d' j + (Finsupp.single i p : Fin 3 →₀ ℕ) j := fun j => by
      rw [← Finsupp.add_apply, ← hdd]
    have hmon : monomial d c = X i ^ p * monomial d' c := by
      conv_lhs => rw [hdd]
      rw [monomial_add_single, mul_comm]
    have hxq : X i * monomial d' c = monomial (Finsupp.single i 1 + d') c := by
      rw [monomial_single_add, pow_one]
    have hdeg' : d'.degree + p = n := by
      have h := congrArg Finsupp.degree hdd
      rw [map_add, Finsupp.degree_single, hd] at h
      exact h.symm
    have hsum : ∑ j, X j ^ p *
        (Pi.single i (monomial d' c) : Fin 3 → MvPolynomial (Fin 3) (ZMod p)) j
          = X i ^ p * monomial d' c := by
      rw [Fintype.sum_eq_single i]
      · rw [Pi.single_eq_same]
      · intro j hj
        rw [Pi.single_eq_of_ne hj, mul_zero]
    refine ⟨Pi.single i (monomial d' c), 0, ?_, Submodule.zero_mem _, map_zero _, fun j => ?_⟩
    · rw [add_zero, hsum, hmon]
    · by_cases hj : j = i
      · rw [hj, Pi.single_eq_same, hxq]
        refine ⟨?_, ?_⟩
        · rw [mem_restrictDegree]
          intro s hs k
          have hsd : s = Finsupp.single i 1 + d' :=
            Finset.mem_singleton.1 (support_monomial_subset hs)
          rw [hsd, Finsupp.add_apply]
          have hk := hcoord k
          by_cases hk' : k = i
          · rw [hk', Finsupp.single_eq_same] at hk ⊢
            omega
          · have := h2 k hk'
            rw [Finsupp.single_eq_of_ne hk'] at hk ⊢
            omega
        · have hne : n ≠ (Finsupp.single i 1 + d').degree := by
            rw [map_add, Finsupp.degree_single]; omega
          rw [homogeneousComponent_of_mem
            ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_monomial c rfl))]
          simp only [hne, ↓reduceIte]
      · rw [Pi.single_eq_of_ne hj, mul_zero]
        exact ⟨Submodule.zero_mem _, map_zero _⟩

theorem pure_coeff (H : MvPolynomial (Fin 3) (ZMod p)) (n : ℕ) (hH : H.IsHomogeneous n)
    (hv : ∀ u : Fin 3 → ZMod p, eval u H = 0) (i : Fin 3) :
    H.coeff (Finsupp.single i n) = 0 := by
  classical
  by_contra hne
  have hmem : Finsupp.single i n ∈ H.support := mem_support_iff.2 hne
  have h := hv (Pi.single i 1)
  rw [eval_eq', Finset.sum_eq_single_of_mem _ hmem] at h
  · have hprod : ∏ j, (Pi.single i (1 : ZMod p) : Fin 3 → ZMod p) j ^
        (Finsupp.single i n : Fin 3 →₀ ℕ) j = 1 := by
      apply Finset.prod_eq_one
      intro j _
      by_cases hj : j = i
      · rw [hj, Pi.single_eq_same, one_pow]
      · rw [Finsupp.single_eq_of_ne hj, pow_zero]
    rw [hprod, mul_one] at h
    exact hne h
  · intro d hd hdne
    have hdeg : d.degree = n := by
      by_contra hcon
      exact (mem_support_iff.1 hd) (hH.coeff_eq_zero hcon)
    have hex : ∃ j, j ≠ i ∧ d j ≠ 0 := by
      by_contra hcon0
      have hcon : ∀ k, k ≠ i → d k = 0 := fun k hk => by
        by_contra h0
        exact hcon0 ⟨k, hk, h0⟩
      apply hdne
      ext j
      by_cases hj : j = i
      · rw [hj, Finsupp.single_eq_same, ← hdeg, Finsupp.degree_eq_sum,
          Fintype.sum_eq_single i (fun k hk => hcon k hk)]
      · rw [Finsupp.single_eq_of_ne hj]; exact hcon j hj
    obtain ⟨j, hj, hdj⟩ := hex
    have hz : ∏ k, (Pi.single i (1 : ZMod p) : Fin 3 → ZMod p) k ^ d k = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [Pi.single_eq_of_ne hj, zero_pow hdj]
    rw [hz, mul_zero]

theorem weak_form (H : MvPolynomial (Fin 3) (ZMod p)) (n : ℕ) (hn : n + 1 ≤ 2 * p)
    (hH : H.IsHomogeneous n) (hv : ∀ u : Fin 3 → ZMod p, eval u H = 0) :
    ∃ V : Fin 3 → MvPolynomial (Fin 3) (ZMod p),
      H = X 0 ^ p * V 0 + X 1 ^ p * V 1 + X 2 ^ p * V 2 ∧ X 0 * V 0 + X 1 * V 1 + X 2 * V 2 = 0 := by
  classical
  have h4 : Good n (∑ d ∈ H.support, monomial d (H.coeff d)) := by
    apply good_sum
    intro d hd
    have hdeg : d.degree = n := by
      by_contra hcon
      exact (mem_support_iff.1 hd) (hH.coeff_eq_zero hcon)
    refine good_monomial n hn d hdeg (fun i hdi => ?_) _
    apply mem_support_iff.1 hd
    rw [hdi]
    exact pure_coeff H n hH hv i
  rw [support_sum_monomial_coeff] at h4
  obtain ⟨Q, Rem, hf, hRem, hRemh, hQ⟩ := h4
  have hg_mem : ∑ i, X i * Q i + Rem ∈ restrictDegree (Fin 3) (ZMod p) (p - 1) :=
    Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => (hQ i).1) hRem
  have hg_eval : ∀ u : Fin 3 → ZMod p, eval u (∑ i, X i * Q i + Rem) = 0 := by
    intro u
    have h := hv u
    rw [hf] at h
    simp only [map_add, map_sum, map_mul, map_pow, eval_X, ZMod.pow_card] at h ⊢
    exact h
  have hg0 : ∑ i, X i * Q i + Rem = 0 :=
    eq_zero_of_eval_eq_zero (Fin 3) (ZMod p) _ hg_eval (by rw [ZMod.card]; exact hg_mem)
  have hRem0 : Rem = 0 := by
    have h5 := congrArg (homogeneousComponent n) hg0
    rw [map_add, map_sum, Finset.sum_eq_zero (fun i _ => (hQ i).2), zero_add, hRemh,
      map_zero] at h5
    exact h5
  refine ⟨Q, ?_, ?_⟩
  · rw [hf, hRem0, add_zero, Fin.sum_univ_three]
  · rw [hRem0, add_zero, Fin.sum_univ_three] at hg0
    exact hg0

/-! ### Homogeneous components and the determinant form -/

/-- Multiplying by a homogeneous polynomial shifts homogeneous components. -/
theorem hc_mul (c h : MvPolynomial (Fin 3) (ZMod p)) (j : ℕ) (hh : h.IsHomogeneous j) (n : ℕ) :
    homogeneousComponent n (c * h) = if j ≤ n then homogeneousComponent (n - j) c * h else 0 := by
  classical
  have hc : c * h = ∑ i ∈ Finset.range (c.totalDegree + 1), homogeneousComponent i c * h := by
    rw [← Finset.sum_mul, sum_homogeneousComponent]
  have key : ∀ i, homogeneousComponent n (homogeneousComponent i c * h)
      = if n = i + j then homogeneousComponent i c * h else 0 := fun i =>
    homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i c).mul hh)
  rw [hc, map_sum]
  simp only [key]
  by_cases hjn : j ≤ n
  · rw [ite_eq_left hjn]
    refine (Finset.sum_eq_single (n - j) ?_ ?_).trans ?_
    · intro i _ hi
      rw [ite_eq_right (by omega)]
    · intro hnot
      have hlt : c.totalDegree < n - j := by
        simp only [Finset.mem_range] at hnot
        omega
      rw [homogeneousComponent_eq_zero _ _ hlt, zero_mul, ite_self]
    · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right hjn]
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right (by omega)]

/-- The endomorphism of the polynomial ring that sets `X k` to zero. -/
def kill (p : ℕ) (k : Fin 3) :
    MvPolynomial (Fin 3) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 3) (ZMod p) :=
  aeval (fun i => if i = k then 0 else X i)

theorem kill_X (k i : Fin 3) :
    kill p k (X i) = if i = k then (0 : MvPolynomial (Fin 3) (ZMod p)) else X i := by
  rw [kill, aeval_X]

theorem kill_spec (k : Fin 3) (f : MvPolynomial (Fin 3) (ZMod p)) :
    ∃ g, f = X k * g + kill p k f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    rw [kill, aeval_C, algebraMap_eq]
    ring
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨a + b, ?_⟩
    rw [map_add]
    linear_combination ha + hb
  | mul_X f i hf =>
    obtain ⟨a, ha⟩ := hf
    by_cases hik : i = k
    · subst hik
      refine ⟨f, ?_⟩
      rw [map_mul, kill_X, ite_eq_left rfl]
      ring
    · refine ⟨a * X i, ?_⟩
      rw [map_mul, kill_X, ite_eq_right hik]
      linear_combination X i * ha

/-- Exactness of the Koszul complex of `X 0, X 1, X 2` at the middle: a vector orthogonal to `X`
is a cross product `X × W`. -/
theorem koszul (V : Fin 3 → MvPolynomial (Fin 3) (ZMod p))
    (h : X 0 * V 0 + X 1 * V 1 + X 2 * V 2 = 0) :
    ∃ W : Fin 3 → MvPolynomial (Fin 3) (ZMod p),
      V 0 = X 1 * W 2 - X 2 * W 1 ∧ V 1 = X 2 * W 0 - X 0 * W 2 ∧ V 2 = X 0 * W 1 - X 1 * W 0 := by
  have k00 : kill p 0 (X 0) = 0 := by rw [kill_X, ite_eq_left rfl]
  have k01 : kill p 0 (X 1) = X 1 := by rw [kill_X, ite_eq_right (by decide)]
  have k02 : kill p 0 (X 2) = X 2 := by rw [kill_X, ite_eq_right (by decide)]
  have k11 : kill p 1 (X 1) = 0 := by rw [kill_X, ite_eq_left rfl]
  have k12 : kill p 1 (X 2) = X 2 := by rw [kill_X, ite_eq_right (by decide)]
  have hX : ∀ i : Fin 3, (X i : MvPolynomial (Fin 3) (ZMod p)) ≠ 0 := fun i => X_ne_zero i
  have h0 : X 1 * kill p 0 (V 1) + X 2 * kill p 0 (V 2) = 0 := by
    have := congrArg (kill p 0) h
    rw [map_add, map_add, map_mul, map_mul, map_mul, k00, k01, k02, map_zero, zero_mul,
      zero_add] at this
    exact this
  have h1 : X 2 * kill p 1 (kill p 0 (V 2)) = 0 := by
    have := congrArg (kill p 1) h0
    rw [map_add, map_mul, map_mul, k11, k12, map_zero, zero_mul, zero_add] at this
    exact this
  have h1' : kill p 1 (kill p 0 (V 2)) = 0 := (mul_eq_zero.mp h1).resolve_left (hX 2)
  obtain ⟨B, hB⟩ := kill_spec (p := p) 1 (kill p 0 (V 2))
  rw [h1', add_zero] at hB
  obtain ⟨A, hA⟩ := kill_spec (p := p) 0 (V 2)
  have V2eq : V 2 = X 0 * A + X 1 * B := by rw [← hB]; exact hA
  have h2 : kill p 0 (V 1) = -(X 2 * B) := by
    have h3 : X 1 * (kill p 0 (V 1) + X 2 * B) = 0 := by
      rw [hB] at h0
      linear_combination h0
    have h4 := (mul_eq_zero.mp h3).resolve_left (hX 1)
    linear_combination h4
  obtain ⟨E, hE⟩ := kill_spec (p := p) 0 (V 1)
  have V1eq : V 1 = X 0 * E - X 2 * B := by rw [h2] at hE; linear_combination hE
  have V0eq : V 0 = -(X 1 * E) - X 2 * A := by
    have h5 : X 0 * (V 0 + X 1 * E + X 2 * A) = 0 := by
      linear_combination h - X 1 * V1eq - X 2 * V2eq
    have h6 := (mul_eq_zero.mp h5).resolve_left (hX 0)
    linear_combination h6
  refine ⟨![-B, A, -E], ?_, ?_, ?_⟩
  · show V 0 = X 1 * (-E) - X 2 * A
    rw [V0eq]; ring
  · show V 1 = X 2 * (-B) - X 0 * (-E)
    rw [V1eq]; ring
  · show V 2 = X 0 * A - X 1 * (-B)
    rw [V2eq]; ring

/-- A homogeneous polynomial of the form `det(X^[p], X, W₀)` is zero or has that form with `W`
homogeneous of the complementary degree. -/
theorem det_form (H : MvPolynomial (Fin 3) (ZMod p)) (n : ℕ) (hH : H.IsHomogeneous n)
    (W₀ : Fin 3 → MvPolynomial (Fin 3) (ZMod p)) (h : H = detF p W₀) :
    H = 0 ∨ ∃ e, e + p + 1 = n ∧ ∃ W : Fin 3 → MvPolynomial (Fin 3) (ZMod p),
      (∀ i, (W i).IsHomogeneous e) ∧ H = detF p W := by
  have hD : ∀ a b : Fin 3,
      (X a ^ p * X b - X b ^ p * X a : MvPolynomial (Fin 3) (ZMod p)).IsHomogeneous (p + 1) :=
    fun a b => ((isHomogeneous_X_pow a p).mul (isHomogeneous_X (ZMod p) b)).sub
      ((isHomogeneous_X_pow b p).mul (isHomogeneous_X (ZMod p) a))
  have expand : ∀ W : Fin 3 → MvPolynomial (Fin 3) (ZMod p),
      detF p W = W 0 * (X 1 ^ p * X 2 - X 2 ^ p * X 1) + W 1 * (X 2 ^ p * X 0 - X 0 ^ p * X 2)
        + W 2 * (X 0 ^ p * X 1 - X 1 ^ p * X 0) := fun W => by
    unfold detF; ring
  have hcomp : H = homogeneousComponent n (detF p W₀) := by
    rw [← h, homogeneousComponent_eq_self hH]
  rw [expand, map_add, map_add, hc_mul _ _ (p + 1) (hD 1 2) n, hc_mul _ _ (p + 1) (hD 2 0) n,
    hc_mul _ _ (p + 1) (hD 0 1) n] at hcomp
  by_cases hn : p + 1 ≤ n
  · right
    simp only [ite_eq_left hn] at hcomp
    refine ⟨n - (p + 1), by omega, fun i => homogeneousComponent (n - (p + 1)) (W₀ i),
      fun i => homogeneousComponent_isHomogeneous _ _, ?_⟩
    rw [expand]
    exact hcomp
  · left
    simp only [ite_eq_right hn, add_zero] at hcomp
    exact hcomp

/-! ### Interpolation with polynomial coefficients -/

/-- A product divides `E` as soon as each class of a reflexive transitive relation does and
factors in different classes are relatively prime. -/
theorem prod_dvd_of_classes {ι α : Type*} [CommMonoid α] [DecompositionMonoid α]
    (rel : ι → ι → Prop) [DecidableRel rel] (hrefl : ∀ s, rel s s)
    (htrans : ∀ s t u, rel s t → rel t u → rel s u) (f : ι → α) (E : α) (S : Finset ι) :
    (∀ s ∈ S, ∀ t ∈ S, ¬ rel s t → IsRelPrime (f s) (f t)) →
    (∀ s ∈ S, ∏ t ∈ S.filter (rel s), f t ∣ E) → ∏ t ∈ S, f t ∣ E := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hrp hcl
    rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · simp
    · rw [← Finset.prod_filter_mul_prod_filter_not S (rel s₀) f]
      have hss : S.filter (fun t => ¬ rel s₀ t) ⊂ S :=
        Finset.filter_ssubset.2 ⟨s₀, hs₀, fun h => h (hrefl s₀)⟩
      have h2 : ∏ t ∈ S.filter (fun t => ¬ rel s₀ t), f t ∣ E := by
        apply ih _ hss
        · intro s hs t ht hst
          exact hrp s (Finset.mem_filter.1 hs).1 t (Finset.mem_filter.1 ht).1 hst
        · intro s hs
          exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ f
            (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
            (hcl s (Finset.mem_filter.1 hs).1)
      refine IsRelPrime.mul_dvd ?_ (hcl s₀ hs₀) h2
      refine IsRelPrime.prod_left fun c hc => IsRelPrime.prod_right fun t ht => ?_
      have hc' := Finset.mem_filter.1 hc
      have ht' := Finset.mem_filter.1 ht
      exact hrp c hc'.1 t ht'.1 fun hct => ht'.2 (htrans _ _ _ hc'.2 hct)

/-- Over a domain, a polynomial vanishing at distinct nodes is divisible by the node product. -/
theorem prod_X_sub_C_dvd_of_roots {R : Type*} [CommRing R] [IsDomain R] {ι : Type*} (z : ι → R)
    (hz : Function.Injective z) (S : Finset ι) :
    ∀ Q : Polynomial R, (∀ t ∈ S, Q.eval (z t) = 0) →
      ∏ t ∈ S, (Polynomial.X - Polynomial.C (z t)) ∣ Q := by
  classical
  induction S using Finset.induction_on with
  | empty => intro Q _; simp
  | insert t₀ S ht₀ ih =>
    intro Q hQ
    obtain ⟨Q', rfl⟩ : Polynomial.X - Polynomial.C (z t₀) ∣ Q :=
      Polynomial.dvd_iff_isRoot.2 (hQ t₀ (Finset.mem_insert_self _ _))
    rw [Finset.prod_insert ht₀]
    refine mul_dvd_mul_left _ (ih Q' fun t ht => ?_)
    have h := hQ t (Finset.mem_insert_of_mem ht)
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (hz (sub_eq_zero.1 h)) (fun e => ht₀ (by rw [← e]; exact ht))
    · exact h

/-- The points of `C'` lie on the line through `a` with direction `v`; there the data `t·W` are
affine in the node `t·X`, so the node differences from `a` jointly divide the defect at `a`. -/
theorem line_dvd (W : Fin 3 → MvPolynomial (Fin 3) (ZMod p))
    (P : Polynomial (MvPolynomial (Fin 3) (ZMod p))) (C' : Finset (Fin 3 → ZMod p))
    (a v : Fin 3 → ZMod p) (m : MvPolynomial (Fin 3) (ZMod p))
    (hm : dotW W v = lin v * m)
    (hP : ∀ t ∈ C', P.eval (lin t) = dotW W t)
    (hC : ∀ t ∈ C', ∃ c : ZMod p, a - t = c • v) :
    ∏ t ∈ C', (lin a - lin t) ∣ dotW W a - P.eval (lin a) := by
  obtain ⟨Pl, hPl⟩ : ∃ Pl : Polynomial (MvPolynomial (Fin 3) (ZMod p)),
      Pl = Polynomial.C (dotW W a) + Polynomial.C m * (Polynomial.X - Polynomial.C (lin a)) :=
    ⟨_, rfl⟩
  have hroot : ∀ t ∈ C', (P - Pl).eval (lin t) = 0 := by
    intro t ht
    obtain ⟨c, hc⟩ := hC t ht
    have h1 : lin a - lin t = C c * lin v := by rw [← lin_sub, hc, lin_smul]
    have h2 : dotW W a - dotW W t = C c * (lin v * m) := by rw [← dotW_sub, hc, dotW_smul, hm]
    rw [Polynomial.eval_sub, hP t ht, hPl]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X]
    linear_combination (-1 : MvPolynomial (Fin 3) (ZMod p)) * h2 + m * h1
  obtain ⟨Q, hQ⟩ := prod_X_sub_C_dvd_of_roots (fun t => lin t) lin_injective C' (P - Pl) hroot
  have hev := congrArg (Polynomial.eval (lin a)) hQ
  rw [Polynomial.eval_mul, Polynomial.eval_prod] at hev
  simp only [hPl, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X] at hev
  refine ⟨-(Q.eval (lin a)), ?_⟩
  linear_combination (-1 : MvPolynomial (Fin 3) (ZMod p)) * hev

/-- Integral interpolation: if `(y - x)·X` divides `(y - x)·W` for all distinct `x, y ∈ A`, the data
`s·W` are the values at the nodes `s·X` of a polynomial with polynomial coefficients. -/
theorem interp (A : Finset (Fin 3 → ZMod p)) (W : Fin 3 → MvPolynomial (Fin 3) (ZMod p))
    (hdiv : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → lin (y - x) ∣ dotW W (y - x)) :
    ∃ P : Polynomial (MvPolynomial (Fin 3) (ZMod p)), ∀ s ∈ A, P.eval (lin s) = dotW W s := by
  classical
  suffices h : ∀ S : Finset (Fin 3 → ZMod p), S ⊆ A →
      ∃ P : Polynomial (MvPolynomial (Fin 3) (ZMod p)), ∀ s ∈ S, P.eval (lin s) = dotW W s from
    h A (Finset.Subset.refl A)
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨0, fun s hs => absurd hs (Finset.notMem_empty s)⟩
  | insert a S ha ih =>
    intro hSA
    have haA : a ∈ A := hSA (Finset.mem_insert_self _ _)
    have hS : S ⊆ A := fun s hs => hSA (Finset.mem_insert_of_mem hs)
    obtain ⟨P, hP⟩ := ih hS
    have hN : ∏ t ∈ S, (lin a - lin t) ∣ dotW W a - P.eval (lin a) := by
      refine prod_dvd_of_classes (fun s t : Fin 3 → ZMod p => ∃ c : ZMod p, a - t = c • (a - s))
        (fun s => ⟨1, by simp⟩) ?_ (fun t => lin a - lin t) _ S ?_ ?_
      · rintro s t u ⟨c, hc⟩ ⟨d, hd⟩
        exact ⟨d * c, by rw [hd, hc, smul_smul]⟩
      · intro s hs t ht hst
        have hne : a - s ≠ 0 := fun h => ha (by rw [sub_eq_zero.1 h]; exact hs)
        have hrel := lin_isRelPrime hne (b := a - t) (fun c hc => hst ⟨c, hc⟩)
        rw [lin_sub, lin_sub] at hrel
        exact hrel
      · intro s hs
        have hsa : s ≠ a := fun h => ha (h ▸ hs)
        obtain ⟨m, hm⟩ := hdiv s (hS hs) a haA hsa
        exact line_dvd W P _ a (a - s) m hm (fun t ht => hP t (Finset.mem_filter.1 ht).1)
          (fun t ht => (Finset.mem_filter.1 ht).2)
    obtain ⟨c, hc⟩ := hN
    refine ⟨P + Polynomial.C c * ∏ t ∈ S, (Polynomial.X - Polynomial.C (lin t)), ?_⟩
    intro s hs
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    rcases Finset.mem_insert.1 hs with hsa | hs'
    · rw [hsa]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      linear_combination (-1 : MvPolynomial (Fin 3) (ZMod p)) * hc
    · have hz : ∏ t ∈ S, Polynomial.eval (lin s) (Polynomial.X - Polynomial.C (lin t)) = 0 :=
        Finset.prod_eq_zero hs' (by simp)
      rw [hz, mul_zero, add_zero]
      exact hP s hs'

/-! ### Low moments force a radial vector -/

/-- `∂_i (s·X) = s_i`. -/
theorem pderiv_lin (s : Fin 3 → ZMod p) (i : Fin 3) : pderiv i (lin s) = C (s i) := by
  classical
  simp only [lin, dotW, map_sum, pderiv_C_mul, pderiv_X]
  simp [Pi.single_apply]

/-- If the power sum `M_{k+1}` vanishes and `k + 1 < p`, then `∑_s (s·X)^k (s·W) = 0`
(apply the derivation `∑ W_i ∂_i` to `M_{k+1}`). -/
theorem moment_deriv (A : Finset (Fin 3 → ZMod p)) (W : Fin 3 → MvPolynomial (Fin 3) (ZMod p))
    (k : ℕ) (hk : k + 1 < p) (h0 : mom A (k + 1) = 0) :
    ∑ s ∈ A, lin s ^ k * dotW W s = 0 := by
  have h1 : ∀ i : Fin 3,
      ∑ s ∈ A, ((k + 1 : ℕ) : MvPolynomial (Fin 3) (ZMod p)) * lin s ^ k * C (s i) = 0 := by
    intro i
    have h : pderiv i (mom A (k + 1)) = pderiv i 0 := by rw [h0]
    rw [mom, map_sum, map_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pderiv_pow, pderiv_lin, Nat.add_sub_cancel]
  have h2 : ((k + 1 : ℕ) : MvPolynomial (Fin 3) (ZMod p)) * ∑ s ∈ A, lin s ^ k * dotW W s
      = ∑ i : Fin 3, W i *
          ∑ s ∈ A, ((k + 1 : ℕ) : MvPolynomial (Fin 3) (ZMod p)) * lin s ^ k * C (s i) := by
    rw [Fin.sum_univ_three]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dotW_eq]
    ring
  have h3 : ((k + 1 : ℕ) : MvPolynomial (Fin 3) (ZMod p)) * ∑ s ∈ A, lin s ^ k * dotW W s = 0 := by
    rw [h2]
    exact Finset.sum_eq_zero fun i _ => by rw [h1 i, mul_zero]
  have hne : ((k + 1 : ℕ) : MvPolynomial (Fin 3) (ZMod p)) ≠ 0 := by
    intro h
    have h' : (C ((k + 1 : ℕ) : ZMod p) : MvPolynomial (Fin 3) (ZMod p)) = 0 := by
      rw [map_natCast]
      exact h
    rw [C_eq_zero, ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (Nat.succ_pos k) h'
    omega
  exact (mul_eq_zero.mp h3).resolve_left hne

/-- Degree truncation: an interpolant of the degree-`e` data `s ↦ s·W` at the nodes `s·X`
may be cut off at `T`-degree `e`. -/
theorem trunc (A : Finset (Fin 3 → ZMod p)) (e : ℕ) (W : Fin 3 → MvPolynomial (Fin 3) (ZMod p))
    (hW : ∀ i, (W i).IsHomogeneous e)
    (P : Polynomial (MvPolynomial (Fin 3) (ZMod p))) (hP : ∀ s ∈ A, P.eval (lin s) = dotW W s) :
    ∃ c : ℕ → MvPolynomial (Fin 3) (ZMod p),
      ∀ s ∈ A, dotW W s = ∑ j ∈ Finset.range (e + 1), c j * lin s ^ j := by
  refine ⟨fun j => homogeneousComponent (e - j) (P.coeff j), fun s hs => ?_⟩
  have hhom : (dotW W s).IsHomogeneous e := by
    unfold dotW
    exact IsHomogeneous.sum _ _ _ fun i _ => (hW i).C_mul (s i)
  have h1 : dotW W s = ∑ j ∈ Finset.range (P.natDegree + e + 1), P.coeff j * lin s ^ j := by
    rw [← hP s hs]
    exact Polynomial.eval_eq_sum_range' (by omega) _
  have h2 : homogeneousComponent e (dotW W s)
      = homogeneousComponent e (∑ j ∈ Finset.range (P.natDegree + e + 1), P.coeff j * lin s ^ j) := by
    rw [← h1]
  rw [homogeneousComponent_eq_self hhom, map_sum] at h2
  have h3 : ∀ j ∈ Finset.range (P.natDegree + e + 1),
      homogeneousComponent e (P.coeff j * lin s ^ j)
        = if j ≤ e then homogeneousComponent (e - j) (P.coeff j) * lin s ^ j else 0 := by
    intro j _
    have hj : (lin s ^ j).IsHomogeneous j := by
      simpa using (lin_isHomogeneous s).pow j
    exact hc_mul (P.coeff j) (lin s ^ j) j hj e
  rw [Finset.sum_congr rfl h3, ← Finset.sum_filter] at h2
  rw [h2]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The coefficients of index `2 ≤ j ≤ e` vanish (downward induction, using the first nonzero
moment `M_r`). -/
theorem top_zero (A : Finset (Fin 3 → ZMod p))
    (r : ℕ) (hrp : r < p) (hMr : mom A r ≠ 0) (hlow : ∀ j < r, mom A j = 0)
    (e : ℕ) (he : e ≤ r) (W : Fin 3 → MvPolynomial (Fin 3) (ZMod p))
    (c : ℕ → MvPolynomial (Fin 3) (ZMod p))
    (hw : ∀ s ∈ A, dotW W s = ∑ j ∈ Finset.range (e + 1), c j * lin s ^ j) :
    ∀ d j, j + d = e → 2 ≤ j → c j = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j hj hj2
    have hhi : ∀ i, j < i → i ≤ e → c i = 0 := fun i h1 h2 =>
      ih (e - i) (by omega) i (by omega) (by omega)
    have hw' : ∀ s ∈ A, dotW W s = ∑ i ∈ Finset.range (j + 1), c i * lin s ^ i := by
      intro s hs
      rw [hw s hs]
      symm
      apply Finset.sum_subset
      · intro i hi
        simp only [Finset.mem_range] at hi ⊢
        omega
      · intro i hi hni
        simp only [Finset.mem_range] at hi hni
        rw [hhi i (by omega) (by omega), zero_mul]
    have hT : ∑ s ∈ A, lin s ^ (r - j) * dotW W s = 0 :=
      moment_deriv A W (r - j) (by omega) (hlow _ (by omega))
    have hsum : ∑ s ∈ A, lin s ^ (r - j) * dotW W s = c j * mom A r := by
      calc ∑ s ∈ A, lin s ^ (r - j) * dotW W s
          = ∑ s ∈ A, ∑ i ∈ Finset.range (j + 1), c i * lin s ^ (r - j + i) := by
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [hw' s hs, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [pow_add]
            ring
        _ = ∑ i ∈ Finset.range (j + 1), c i * mom A (r - j + i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mom, Finset.mul_sum]
        _ = c j * mom A r := by
            rw [Finset.sum_range_succ]
            have h0 : ∑ i ∈ Finset.range j, c i * mom A (r - j + i) = 0 :=
              Finset.sum_eq_zero fun i hi => by
                have hi' := Finset.mem_range.mp hi
                rw [hlow _ (by omega), mul_zero]
            rw [h0, zero_add, Nat.sub_add_cancel (by omega)]
    rw [hsum] at hT
    exact (mul_eq_zero.mp hT).resolve_right hMr

/-- Lemma 7.3 endgame: an interpolant of the data `s ↦ s·W` forces `W = qX`. -/
theorem radial (A : Finset (Fin 3 → ZMod p))
    (hnp : ∀ u : Fin 3 → ZMod p, u ≠ 0 → ∃ x ∈ A, ∃ y ∈ A, ∑ i, x i * u i ≠ ∑ i, y i * u i)
    (r : ℕ) (hrp : r < p) (hMr : mom A r ≠ 0) (hlow : ∀ j < r, mom A j = 0)
    (e : ℕ) (he : e ≤ r) (W : Fin 3 → MvPolynomial (Fin 3) (ZMod p))
    (hW : ∀ i, (W i).IsHomogeneous e)
    (P : Polynomial (MvPolynomial (Fin 3) (ZMod p))) (hP : ∀ s ∈ A, P.eval (lin s) = dotW W s) :
    ∃ q : MvPolynomial (Fin 3) (ZMod p), ∀ i, W i = q * X i := by
  obtain ⟨c, hw⟩ := trunc A e W hW P hP
  have htop : ∀ j, 2 ≤ j → j ≤ e → c j = 0 := fun j h2 hje =>
    top_zero A r hrp hMr hlow e he W c hw (e - j) j (by omega) h2
  -- the data are affine in the node
  have hlin : ∃ q : MvPolynomial (Fin 3) (ZMod p), ∀ s ∈ A, dotW W s = c 0 + q * lin s := by
    rcases Nat.eq_zero_or_pos e with he0 | he0
    · refine ⟨0, fun s hs => ?_⟩
      have h := hw s hs
      rw [he0, Finset.sum_range_one, pow_zero, mul_one] at h
      rw [h, zero_mul, add_zero]
    · refine ⟨c 1, fun s hs => ?_⟩
      have h2 : ∑ j ∈ Finset.range 2, c j * lin s ^ j
          = ∑ j ∈ Finset.range (e + 1), c j * lin s ^ j := by
        apply Finset.sum_subset
        · intro i hi
          simp only [Finset.mem_range] at hi ⊢
          omega
        · intro i hi hni
          simp only [Finset.mem_range] at hi hni
          rw [htop i (by omega) (by omega), zero_mul]
      rw [hw s hs, ← h2, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  obtain ⟨q, hq⟩ := hlin
  have hd : ∀ x ∈ A, ∀ y ∈ A, dotW W (y - x) = q * lin (y - x) := by
    intro x hx y hy
    rw [dotW_sub, lin_sub, hq y hy, hq x hx]
    ring
  have key : ∀ v : Fin 3 → ZMod p,
      dotW W v - q * lin v = ∑ i, C (v i) * (W i - q * X i) := by
    intro v
    rw [dotW_eq, lin_eq, Fin.sum_univ_three]
    ring
  have hY : ∀ x ∈ A, ∀ y ∈ A, ∀ m : Fin 3 →₀ ℕ,
      ∑ i, (y i - x i) * (W i - q * X i).coeff m = 0 := by
    intro x hx y hy m
    have h : (∑ i, C ((y - x) i) * (W i - q * X i)).coeff m = 0 := by
      rw [← key, hd x hx y hy, sub_self]
      simp
    rw [coeff_sum] at h
    simp only [coeff_C_mul, Pi.sub_apply] at h
    exact h
  refine ⟨q, fun i => ?_⟩
  by_contra hne
  have hne' : W i - q * X i ≠ 0 := fun h => hne (sub_eq_zero.mp h)
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hne'
  have hu : (fun i => (W i - q * X i).coeff m) ≠ 0 := fun h => hm (congrFun h i)
  obtain ⟨x, hx, y, hy, hxy⟩ := hnp _ hu
  apply hxy
  have h3 : ∑ i, y i * (W i - q * X i).coeff m - ∑ i, x i * (W i - q * X i).coeff m = 0 := by
    rw [← Finset.sum_sub_distrib, ← hY x hx y hy m]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact (sub_eq_zero.mp h3).symm

/-! ### Glue: from the statement to polynomials -/

/-- Nonplanarity in functional form: no nonzero linear functional is constant on `A`. -/
theorem nonplanar_dot (A : Finset (Fin 3 → ZMod p)) (hcard : A.card = p)
    (hnonplanar : ¬ ∃ (a : Fin 3 → ZMod p) (W : Submodule (ZMod p) (Fin 3 → ZMod p)),
      Module.finrank (ZMod p) W = 2 ∧ ∀ x ∈ A, x - a ∈ W)
    (u : Fin 3 → ZMod p) (hu : u ≠ 0) :
    ∃ x ∈ A, ∃ y ∈ A, ∑ i, x i * u i ≠ ∑ i, y i * u i := by
  by_contra hcon
  push Not at hcon
  have hA : A.Nonempty := by
    rw [← Finset.card_pos, hcard]; exact (Fact.out : p.Prime).pos
  obtain ⟨a, ha⟩ := hA
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual (ZMod p) (Fin 3 → ZMod p), ∀ x, φ x = ∑ i, x i * u i :=
    ⟨∑ i, u i • LinearMap.proj i, fun x => by simp [LinearMap.sum_apply, mul_comm]⟩
  have hφ0 : φ ≠ 0 := by
    intro h0
    apply hu
    funext i
    have h1 := hφ (Pi.single i 1)
    rw [h0] at h1
    simpa [Pi.single_apply] using h1.symm
  have hrank := Module.Dual.finrank_ker_add_one_of_ne_zero hφ0
  rw [Module.finrank_fin_fun] at hrank
  refine hnonplanar ⟨a, LinearMap.ker φ, by omega, fun x hx => ?_⟩
  rw [LinearMap.mem_ker, map_sub, hφ, hφ, hcon x hx a ha, sub_self]

/-- A set of fewer than `k` directions gives fewer than `k` nonzero vectors such that every
difference of two points of `A` is a multiple of one of them. -/
theorem exists_dirs (A : Finset (Fin 3 → ZMod p)) (k : ℕ)
    (hk : Set.ncard {L : Submodule (ZMod p) (Fin 3 → ZMod p) |
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ L = Submodule.span (ZMod p) {y - x}} < k) :
    ∃ V : Finset (Fin 3 → ZMod p), V.card < k ∧ (∀ v ∈ V, v ≠ 0) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ v ∈ V, ∃ c : ZMod p, y - x = c • v := by
  classical
  have hfin : Set.Finite {L : Submodule (ZMod p) (Fin 3 → ZMod p) |
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ L = Submodule.span (ZMod p) {y - x}} := by
    apply Set.Finite.subset
      ((A ×ˢ A).image (fun xy => Submodule.span (ZMod p) {xy.2 - xy.1})).finite_toSet
    rintro L ⟨x, hx, y, hy, -, rfl⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
    exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have hch : ∀ L : Submodule (ZMod p) (Fin 3 → ZMod p), ∃ g : Fin 3 → ZMod p,
      (∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ L = Submodule.span (ZMod p) {y - x}) →
        g ≠ 0 ∧ L = Submodule.span (ZMod p) {g} := by
    intro L
    by_cases hL : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ L = Submodule.span (ZMod p) {y - x}
    · obtain ⟨x, hx, y, hy, hxy, rfl⟩ := hL
      exact ⟨y - x, fun _ => ⟨sub_ne_zero.mpr (Ne.symm hxy), rfl⟩⟩
    · exact ⟨0, fun h => absurd h hL⟩
  choose g hg using hch
  refine ⟨hfin.toFinset.image g, ?_, ?_, ?_⟩
  · calc (hfin.toFinset.image g).card ≤ hfin.toFinset.card := Finset.card_image_le
      _ = _ := (Set.ncard_eq_toFinset_card _ hfin).symm
      _ < k := hk
  · intro v hv
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hv
    exact (hg L (hfin.mem_toFinset.mp hL)).1
  · intro x hx y hy hxy
    have hL : ∃ x' ∈ A, ∃ y' ∈ A, x' ≠ y' ∧
        Submodule.span (ZMod p) {y - x} = Submodule.span (ZMod p) {y' - x'} :=
      ⟨x, hx, y, hy, hxy, rfl⟩
    have hmem : y - x ∈ Submodule.span (ZMod p) {y - x} := Submodule.mem_span_singleton_self _
    rw [(hg _ hL).2] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨_, Finset.mem_image.mpr ⟨_, hfin.mem_toFinset.mpr hL, rfl⟩, c, hc.symm⟩

theorem mom_isHomogeneous (A : Finset (Fin 3 → ZMod p)) (r : ℕ) : (mom A r).IsHomogeneous r := by
  apply IsHomogeneous.sum
  intro s _
  simpa using (lin_isHomogeneous s).pow r

theorem prodlin_isHomogeneous (V : Finset (Fin 3 → ZMod p)) :
    (∏ v ∈ V, lin v).IsHomogeneous V.card := by
  have h := IsHomogeneous.prod V (fun v => lin v) (fun _ => 1) (fun v _ => lin_isHomogeneous v)
  simpa using h

theorem lin_dvd_prodlin (A V : Finset (Fin 3 → ZMod p))
    (hV : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ v ∈ V, ∃ c : ZMod p, y - x = c • v)
    (x : Fin 3 → ZMod p) (hx : x ∈ A) (y : Fin 3 → ZMod p) (hy : y ∈ A) (hxy : x ≠ y) :
    lin (y - x) ∣ ∏ v ∈ V, lin v := by
  obtain ⟨v, hv, c, hc⟩ := hV x hx y hy hxy
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_eq_zero] at hc
    exact hxy hc.symm
  rw [hc, lin_smul]
  have hu : IsUnit (C c : MvPolynomial (Fin 3) (ZMod p)) := (IsUnit.mk0 c hc0).map C
  exact hu.mul_left_dvd.mpr (Finset.dvd_prod_of_mem _ hv)

/-- `M_r · G` vanishes at every point of `F_p³`. -/
theorem vanish (A : Finset (Fin 3 → ZMod p)) (hcard : A.card = p) (V : Finset (Fin 3 → ZMod p))
    (hV : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ v ∈ V, ∃ c : ZMod p, y - x = c • v)
    (r : ℕ) (hr2 : r + 2 ≤ p) (u : Fin 3 → ZMod p) :
    eval u (mom A r * ∏ v ∈ V, lin v) = 0 := by
  classical
  rw [map_mul, mul_eq_zero]
  by_cases hG : eval u (∏ v ∈ V, lin v) = 0
  · exact Or.inr hG
  left
  have hinj : Set.InjOn (fun s : Fin 3 → ZMod p => ∑ i, s i * u i) (A : Set (Fin 3 → ZMod p)) := by
    intro x hx y hy hxy
    by_contra hne
    have hd := lin_dvd_prodlin A V hV x hx y hy hne
    apply hG
    have h1 : eval u (lin (y - x)) = 0 := by
      rw [lin_sub, map_sub, eval_lin, eval_lin]; exact sub_eq_zero.mpr hxy.symm
    obtain ⟨g, hg⟩ := hd
    rw [hg, map_mul, h1, zero_mul]
  have himg : A.image (fun s : Fin 3 → ZMod p => ∑ i, s i * u i) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hcard, ZMod.card]
  have hsum : eval u (mom A r) = ∑ t : ZMod p, t ^ r := by
    rw [← himg, Finset.sum_image hinj]
    simp [mom, eval_lin]
  rw [hsum]
  apply FiniteField.sum_pow_lt_card_sub_one
  rw [ZMod.card]; omega

/-! ### The theorem -/

/-- A set of `p` points of `F_p³` not contained in an affine plane determines at least `p + 2`
directions. -/
theorem directions_ge_p_add_two (p : ℕ) [Fact p.Prime] (A : Finset (Fin 3 → ZMod p)) (hcard : A.card = p)
    (hnonplanar : ¬ ∃ (a : Fin 3 → ZMod p) (W : Submodule (ZMod p) (Fin 3 → ZMod p)),
      Module.finrank (ZMod p) W = 2 ∧ ∀ x ∈ A, x - a ∈ W) :
    p + 2 ≤ Set.ncard {L : Submodule (ZMod p) (Fin 3 → ZMod p) |
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ L = Submodule.span (ZMod p) {y - x}} := by
  by_contra hlt
  rw [not_le] at hlt
  have hnp := nonplanar_dot A hcard hnonplanar
  obtain ⟨V, hVcard, hV0, hV⟩ := exists_dirs A (p + 2) hlt
  obtain ⟨r, -, hr2, hMr, hlow⟩ := exists_moment A hcard hnp
  have hH0 : mom A r * ∏ v ∈ V, lin v ≠ 0 :=
    mul_ne_zero hMr (Finset.prod_ne_zero_iff.mpr fun v hv => lin_ne_zero (hV0 v hv))
  have hHhom : (mom A r * ∏ v ∈ V, lin v).IsHomogeneous (r + V.card) :=
    (mom_isHomogeneous A r).mul (prodlin_isHomogeneous V)
  obtain ⟨Q, hQ1, hQ2⟩ := weak_form (mom A r * ∏ v ∈ V, lin v) (r + V.card) (by omega) hHhom
    (vanish A hcard V hV r hr2)
  obtain ⟨W₀, h0, h1, h2⟩ := koszul Q hQ2
  have hdet0 : mom A r * ∏ v ∈ V, lin v = detF p W₀ := by
    rw [hQ1, h0, h1, h2]; rfl
  rcases det_form _ (r + V.card) hHhom W₀ hdet0 with h | ⟨e, he, W, hW, hdet⟩
  · exact hH0 h
  have hdiv : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → lin (y - x) ∣ dotW W (y - x) := by
    intro x hx y hy hxy
    apply plane_dvd W (sub_ne_zero.mpr (Ne.symm hxy))
    rw [← hdet]
    exact Dvd.dvd.mul_left (lin_dvd_prodlin A V hV x hx y hy hxy) _
  obtain ⟨P, hP⟩ := interp A W hdiv
  obtain ⟨q, hq⟩ := radial A hnp r (by omega) hMr hlow e (by omega) W hW P hP
  apply hH0
  rw [hdet, detF, hq 0, hq 1, hq 2]
  ring

/-- Mattheus's Conjecture 6.2.7: at least `p + 1` directions. -/
theorem mattheus_conjecture (p : ℕ) [Fact p.Prime] (A : Finset (Fin 3 → ZMod p)) (hcard : A.card = p)
    (hnonplanar : ¬ ∃ (a : Fin 3 → ZMod p) (W : Submodule (ZMod p) (Fin 3 → ZMod p)),
      Module.finrank (ZMod p) W = 2 ∧ ∀ x ∈ A, x - a ∈ W) :
    p + 1 ≤ Set.ncard {L : Submodule (ZMod p) (Fin 3 → ZMod p) |
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ L = Submodule.span (ZMod p) {y - x}} :=
  le_trans (Nat.le_succ _) (directions_ge_p_add_two p A hcard hnonplanar)

end MattheusDirections

end
