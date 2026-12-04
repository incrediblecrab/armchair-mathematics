import Mathlib

open MvPolynomial

namespace Problem

def Computes {R : Type} {V : Type} [CommSemiring R] (f : MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < s, l k = f

structure Family (F : Type) [CommSemiring F] where
  vars : ℕ → Type
  [fin : ∀ n, Fintype (vars n)]
  poly : ∀ n, MvPolynomial (vars n) F

attribute [instance] Family.fin

def VP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a ∧
    Computes (f.poly n) (n ^ a + a)}

def VNP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) F),
    ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F ∧
      ∀ n, f.poly n = ∑ e : Fin (r n) → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) (g n)}

def P : Prop := ∀ (F : Type) [Field F], VP F ⊂ VNP F


-- from e01/library/l00
theorem computes_rename {R V W : Type} [CommSemiring R] (h : V → W)
    {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) : Computes (rename h p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => rename h (l i), ?_, k, hk, congrArg (rename h) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
  · exact Or.inl ⟨h v, by simp [hv]⟩
  · exact Or.inr (Or.inl ⟨c, by simp [hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hadd]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hmul]⟩))

-- from e01/library/l01
theorem eval_rename_inl_zero {R V : Type} [CommSemiring R]
    (p : MvPolynomial V R) (e : Fin 0 → Bool) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0))
      (rename (Sum.inl : V → V ⊕ Fin 0) p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all

-- from e01/library/l02
theorem eval_zero_as_rename {R V : Type} [CommSemiring R]
    (q : MvPolynomial (V ⊕ Fin 0) R) (e : Fin 0 → Bool) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0)) q =
      rename (Sum.elim id Fin.elim0 : V ⊕ Fin 0 → V) q := by
  induction q using MvPolynomial.induction_on <;> simp_all
  case mul_X p v ih =>
    cases v with
    | inl j => rfl
    | inr i => exact Fin.elim0 i

-- from e01/library/l03
theorem vp_iff_zero_witness {F : Type} [CommSemiring F] (f : Family F) :
    f ∈ VP F ↔ ∃ g : ∀ n, MvPolynomial (f.vars n ⊕ Fin 0) F,
      ({ vars := fun n => f.vars n ⊕ Fin 0, poly := g } : Family F) ∈ VP F ∧
        ∀ n, f.poly n = ∑ e : Fin 0 → Bool,
          aeval (Sum.elim X fun i => if e i then 1 else 0) (g n) := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun n => rename (Sum.inl : f.vars n → f.vars n ⊕ Fin 0) (f.poly n), ?_, ?_⟩
    · refine ⟨a, fun n => ?_⟩
      obtain ⟨hv, hd, hs⟩ := ha n
      refine ⟨?_, ?_, computes_rename _ hs⟩
      · simpa using hv
      · exact le_trans (MvPolynomial.totalDegree_rename_le _ _) hd
    · intro n
      simp only [eval_rename_inl_zero, Fintype.sum_unique]
  · rintro ⟨g, ⟨a, ha⟩, he⟩
    refine ⟨a, fun n => ?_⟩
    obtain ⟨hv, hd, hs⟩ := ha n
    have hn := he n
    simp only [eval_zero_as_rename, Fintype.sum_unique] at hn
    rw [hn]
    refine ⟨?_, ?_, computes_rename _ hs⟩
    · simpa using hv
    · exact le_trans (MvPolynomial.totalDegree_rename_le _ _) hd

-- from e01/library/l04
theorem vp_subset_vnp (F : Type) [CommSemiring F] : VP F ⊆ VNP F := by
  intro f hf
  obtain ⟨g, hg, he⟩ := (vp_iff_zero_witness f).mp hf
  exact ⟨fun _ => 0, g, hg, he⟩

-- from e01/library/l05
theorem notP_iff_field_eq : ¬ P ↔ ∃ (F : Type) (_ : Field F), VP F = VNP F := by
  classical
  simp only [P, Classical.not_forall]
  constructor
  · rintro ⟨F, inst, hn⟩
    let : Field F := inst
    refine ⟨F, inst, Set.Subset.antisymm (vp_subset_vnp F) ?_⟩
    by_contra h
    exact hn ⟨vp_subset_vnp F, h⟩
  · rintro ⟨F, inst, he⟩
    let : Field F := inst
    refine ⟨F, inst, ?_⟩
    rw [he]
    exact fun h => h.2 (fun _ hx => hx)

-- from e01/library/l06
noncomputable def plugBits {V : Type} {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) (ZMod 2) →ₐ[ZMod 2] MvPolynomial V (ZMod 2) :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

-- from e01/library/l07
theorem plugBits_monomial_falseAt {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) (e : Fin r → Bool)
    (i : Fin r) (hi : d (.inr i) ≠ 0) (he : e i = false) :
    plugBits e (monomial d c) = 0 := by
  classical
  unfold plugBits
  rw [aeval_monomial]
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
  simp [he, hi]

-- from e01/library/l08
theorem sum_plugBits_monomial {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) :
    (∑ e : Fin r → Bool, plugBits e (monomial d c)) =
      if ∀ i, d (.inr i) ≠ 0 then plugBits (fun _ => true) (monomial d c) else 0 := by
  classical
  by_cases hd : ∀ i, d (.inr i) ≠ 0
  · rw [if_pos hd]
    apply Finset.sum_eq_single (fun _ => true)
    · intro e _ he
      by_cases h : ∀ i, e i = true
      · exact (he (funext h)).elim
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact plugBits_monomial_falseAt d c e i (hd i) (by cases h' : e i <;> simp_all)
    · simp
  · rw [if_neg hd]
    push Not at hd
    obtain ⟨i, hi⟩ := hd
    let flip (e : Fin r → Bool) := Function.update e i (!e i)
    apply Finset.sum_ninvolution flip
    · intro e
      have hsame : plugBits (flip e) (monomial d c) = plugBits e (monomial d c) := by
        unfold plugBits
        rw [aeval_monomial, aeval_monomial]
        congr 1
        apply Finset.prod_congr rfl
        rintro (v | j) hj
        · rfl
        · have hji : j ≠ i := by
            intro h
            subst j
            exact Finsupp.mem_support_iff.mp hj hi
          simp [flip, Function.update_of_ne hji]
      rw [hsame, CharTwo.add_self_eq_zero]
    · intro e _ h
      have hh := congrFun h i
      cases hb : e i <;> simp [flip, hb] at hh
    · simp
    · intro e
      funext j
      by_cases h : j = i
      · subst j
        simp [flip]
      · simp [flip, Function.update_of_ne h]

-- from e01/library/l09
theorem sum_plugBits_eq_support_sum {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    (∑ e : Fin r → Bool, plugBits e p) =
      ∑ d ∈ p.support, if ∀ i, d (.inr i) ≠ 0 then
        plugBits (fun _ => true) (monomial d (coeff d p)) else 0 := by
  classical
  calc
    _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support, plugBits e (monomial d (coeff d p)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← map_sum]
      exact congrArg (plugBits e) p.as_sum
    _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool, plugBits e (monomial d (coeff d p)) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => sum_plugBits_monomial d (coeff d p)

-- from e01/library/l10
theorem arity_le_exponent_sum {V : Type} {r : ℕ} (d : (V ⊕ Fin r) →₀ ℕ)
    (hd : ∀ i, d (.inr i) ≠ 0) : r ≤ d.sum (fun _ n => n) := by
  classical
  let t := Finset.univ.image (Sum.inr : Fin r → V ⊕ Fin r)
  have hc : t.card = r := by
    simp [t, Finset.card_image_of_injective _ Sum.inr_injective]
  have hs : t ⊆ d.support := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finsupp.mem_support_iff.mpr (hd i)
  calc
    r = t.card := hc.symm
    _ ≤ d.support.card := Finset.card_le_card hs
    _ = ∑ _v ∈ d.support, 1 := by simp
    _ ≤ ∑ v ∈ d.support, d v := Finset.sum_le_sum fun v hv =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    _ = d.sum (fun _ n => n) := rfl

-- from e01/library/l11
theorem sum_plugBits_zero_of_degree_lt {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (hp : p.totalDegree < r) :
    (∑ e : Fin r → Bool, plugBits e p) = 0 := by
  classical
  rw [sum_plugBits_eq_support_sum]
  apply Finset.sum_eq_zero
  intro d hd
  apply if_neg
  intro hall
  exact (Nat.not_le_of_lt hp) ((arity_le_exponent_sum d hall).trans (le_totalDegree hd))

abbrev K4V (D : Type) := D × (D × D)
abbrev K4S (D : Type) := (D × D) × (D × D)

def k4ShuffleOn (D : Type) : K4S D ≃ K4S D where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def k4TensorOn {D F : Type} [DecidableEq D] [Zero F] [One F]
    (a b c d : K4V D) : F :=
  if a.1 = b.1 ∧ c.1 = d.1 ∧ k4ShuffleOn D (a.2, b.2) = (c.2, d.2) then 1 else 0

private abbrev k4Box {I J K H F : Type} [Mul F]
    (A : Matrix I J F) (B : Matrix K H F) : Matrix (I × K) (J × H) F :=
  Matrix.kroneckerMap (fun x y : F => x * y) A B

private theorem k4_cap {I J K F : Type} [Fintype J] [Fintype K] [Field F]
    (L : Matrix I K F) (R : Matrix K J F) :
    (L * R).rank ≤ Fintype.card K :=
  (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

private theorem k4_cap_add {I J K H F : Type}
    [Fintype J] [Fintype K] [Fintype H] [Field F]
    (L : Matrix I K F) (R : Matrix K J F)
    (S : Matrix I H F) (T : Matrix H J F) :
    (L * R + S * T).rank ≤ Fintype.card K + Fintype.card H := by
  classical
  simpa only [Matrix.fromCols_mul_fromRows, Fintype.card_sum] using
    k4_cap (Matrix.fromCols L S) (Matrix.fromRows R T)

private theorem k4_shared_small {X F : Type} [Fintype X] [Field F] {s : ℕ}
    (hs : s < Fintype.card X)
    (A₀ A₁ B₀ B₁ : Matrix X X F)
    (L₀ L₁ S : Matrix (X × X) (Fin s) F)
    (R₀ R₁ T : Matrix (Fin s) (X × X) F)
    (h00 : (k4Box A₀ B₀ + L₀ * R₀).rank = Fintype.card X * Fintype.card X)
    (h11 : (k4Box A₁ B₁ + L₁ * R₁).rank = Fintype.card X * Fintype.card X)
    (h01 : k4Box A₀ B₁ = S * T) : False := by
  classical
  have hcap : s * Fintype.card X + s < Fintype.card X * Fintype.card X := calc
    _ < s * Fintype.card X + Fintype.card X := Nat.add_lt_add_left hs _
    _ = (s + 1) * Fintype.card X := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hs
  by_cases hz : ∀ u v, B₁ u v = 0
  · have hb : k4Box A₁ B₁ = 0 := by
      ext ⟨x, u⟩ ⟨y, v⟩
      change A₁ x y * B₁ u v = 0
      rw [hz, mul_zero]
    rw [hb, zero_add] at h11
    have hh := k4_cap L₁ R₁
    rw [h11, Fintype.card_fin] at hh
    omega
  · push Not at hz
    obtain ⟨u, v, hv⟩ := hz
    let U : Matrix X (Fin s) F := fun x k => S (x, u) k
    let V : Matrix (Fin s) X F := fun k y => T k (y, v)
    have hscale : U * V = B₁ u v • A₀ := by
      ext x y
      have hh := congrArg (fun M : Matrix (X × X) (X × X) F => M (x, u) (y, v)) h01
      exact hh.symm.trans (mul_comm (A₀ x y) (B₁ u v))
    let W : Matrix X (Fin s) F := (B₁ u v)⁻¹ • U
    have hA : W * V = A₀ := by
      simp [W, Matrix.smul_mul, hscale, smul_smul, hv]
    have hk : k4Box W (1 : Matrix X X F) * k4Box V B₀ = k4Box A₀ B₀ := by
      simpa only [k4Box, hA, one_mul] using
        (Matrix.mul_kronecker_mul W V (1 : Matrix X X F) B₀).symm
    have hh := k4_cap_add (k4Box W (1 : Matrix X X F)) (k4Box V B₀) L₀ R₀
    rw [hk, h00] at hh
    exact hcap.not_ge (by simpa only [Fintype.card_prod, Fintype.card_fin] using hh)

theorem k4_one_crossed_lower {D F : Type} [Fintype D] [DecidableEq D] [Field F]
    (u v : D) (huv : u ≠ v) {s : ℕ}
    (U V : Fin s → K4V D → K4V D → F) (H K : K4V D → K4V D → F)
    (h : ∀ a b c d : K4V D, k4TensorOn a b c d =
      H a c * K b d + ∑ t, U t a b * V t c d) :
    (Fintype.card D) ^ 2 ≤ s := by
  classical
  by_contra! hsmall
  have hs : s < Fintype.card (D × D) := by
    simpa only [Fintype.card_prod, pow_two] using hsmall
  let A (i : D) : Matrix (D × D) (D × D) F := fun x z => H (i, x) (u, z)
  let B (j : D) : Matrix (D × D) (D × D) F := fun y w => K (j, y) (u, w)
  let L (i j : D) : Matrix (K4S D) (Fin s) F := fun r t => U t (i, r.1) (j, r.2)
  let R : Matrix (Fin s) (K4S D) F := fun t c => V t (u, c.1) (u, c.2)
  let M (i j : D) : Matrix (K4S D) (K4S D) F :=
    fun r c => k4TensorOn (i, r.1) (j, r.2) (u, c.1) (u, c.2)
  have he (i j : D) : k4Box (A i) (B j) + L i j * R = M i j := by
    ext r c
    exact (h (i, r.1) (j, r.2) (u, c.1) (u, c.2)).symm
  have hd (i : D) : (k4Box (A i) (B i) + L i i * R).rank =
      Fintype.card (D × D) * Fintype.card (D × D) := by
    have hm : M i i = (1 : Matrix (K4S D) (K4S D) F).submatrix (k4ShuffleOn D)
        (Equiv.refl (K4S D)) := by
      ext r c
      by_cases hrc : k4ShuffleOn D r = c <;>
        simp [M, k4TensorOn, Matrix.submatrix, Matrix.one_apply, hrc]
    rw [he, hm, Matrix.rank_submatrix, Matrix.rank_one]
    exact Fintype.card_prod _ _
  have hz : M u v = 0 := by
    ext r c
    simp [M, k4TensorOn, huv]
  have hoff : k4Box (A u) (B v) = -(L u v) * R := by
    rw [Matrix.neg_mul]
    simpa using congrArg (fun Z : Matrix (K4S D) (K4S D) F => Z - L u v * R)
      ((he u v).trans hz)
  exact k4_shared_small hs (A u) (A v) (B u) (B v)
    (L u u) (L v v) (-(L u v)) R R R (hd u) (hd v) hoff

theorem k4_binary_no_three_one {F : Type} [Field F]
    (U V : Fin 3 → K4V Bool → K4V Bool → F) (H K : K4V Bool → K4V Bool → F) :
    ¬ ∀ a b c d : K4V Bool, k4TensorOn a b c d =
      H a c * K b d + ∑ t, U t a b * V t c d := by
  intro h
  have hh := k4_one_crossed_lower false true (by decide) U V H K h
  norm_num at hh



end Problem
