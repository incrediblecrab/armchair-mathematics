import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


-- from e01/library/l00
theorem independent_certificates_le_sensitivityAt
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (J : Finset (Finset I)) (cert : Finset I → Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, ∀ y : I → Bool,
      (∀ i ∈ cert B, y i = flip x B i) → f y ≠ f x)
    (hind : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint (cert A) B) :
    ∃ y : I → Bool, f y = f x ∧ J.card ≤ sensitivityAt f y := by
  classical
  let U := J.biUnion id
  let Z := U.powerset.filter fun S => f (flip x S) = f x
  have hflip0 : flip x ∅ = x := by
    funext i
    simp [flip]
  have hZ : (∅ : Finset I) ∈ Z :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [hflip0]⟩
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨∅, hZ⟩
  have hs : S ⊆ U ∧ f (flip x S) = f x := by simpa [Z] using hSZ
  have hmiss (B : {B // B ∈ J}) : ∃ i, i ∈ B.val ∧ i ∉ S := by
    by_contra! h
    apply hc B.val B.property (flip x S) ?_ hs.2
    intro i hi
    by_cases hib : i ∈ B.val
    · simp [flip, hib, h i hib]
    · have his : i ∉ S := by
        intro his
        have hiU : i ∈ J.biUnion id := hs.1 his
        obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hiU
        have hne : B.val ≠ A := by
          intro he
          exact hib (he.symm ▸ hiA)
        exact Finset.disjoint_left.mp (hind B.val B.property A hA hne) hi hiA
      simp [flip, hib, his]
  choose g hg hn using hmiss
  have hsing (i : I) (hiU : i ∈ U) (his : i ∉ S) :
      f (flip (flip x S) {i}) ≠ f (flip x S) := by
    have hiZ : insert i S ∉ Z := by
      intro hm
      have hle := hmax (insert i S) hm
      simp [his] at hle
    have hne : f (flip x (insert i S)) ≠ f x := by
      intro he
      exact hiZ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hs.1), he⟩)
    have hflip : flip (flip x S) {i} = flip x (insert i S) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip, his]
      · simp [flip, hk]
    rwa [hflip, hs.2]
  let D : Finset I :=
    Finset.univ.filter fun i => f (flip (flip x S) {i}) ≠ f (flip x S)
  let F : ↥J → ↥D :=
    fun B => ⟨g B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsing _ (Finset.mem_biUnion.mpr ⟨B.val, B.property, hg B⟩) (hn B)⟩⟩
  have hF : Function.Injective F := by
    intro A B hab
    have he : g A = g B := congrArg Subtype.val hab
    by_contra hAB
    have hne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
    exact Finset.disjoint_left.mp (hd A.val A.property B.val B.property hne)
      (hg A) (he.symm ▸ hg B)
  refine ⟨flip x S, hs.2, ?_⟩
  change J.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

theorem wGrowth_gap (F : ℕ → ℝ → Prop) {m d : ℕ} {A L : ℝ}
    (hd : 0 < d) (hL : 1 ≤ L) (hgap : (d : ℝ) * L ^ 2 < m)
    (seed : ∀ n : ℕ, F n ((n : ℝ) * A))
    (step : ∀ (t : ℕ) (K : ℝ), 0 ≤ K → F t K → F (t / d * m) (K * L))
    (hA : 0 ≤ A) (C : ℝ) :
    ∃ (t : ℕ) (K : ℝ), 0 ≤ K ∧ F t K ∧ C * K ^ 2 < t := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hL' : 0 < L := by linarith
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL'
  let μ : ℝ := ((m : ℝ) / d + L ^ 2) / 2
  have hdiv : L ^ 2 < (m : ℝ) / d := (lt_div_iff₀ hd').2 (by linarith)
  have hlo : L ^ 2 < μ := by dsimp [μ]; linarith
  have hhi : μ < (m : ℝ) / d := by dsimp [μ]; linarith
  have hδ : 0 < (m : ℝ) - d * μ := by
    have := (lt_div_iff₀ hd').1 hhi
    linarith
  have hμ : 1 ≤ μ := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L+1 by linarith)]
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((m : ℝ) * d / (m - d * μ)))
  have hN0 : (0 : ℝ) < N := lt_trans (by norm_num : (0 : ℝ) < 1)
    (lt_of_le_of_lt (le_max_left _ _) hN)
  have hNδ : (m : ℝ) * d < N * (m - d * μ) :=
    (div_lt_iff₀ hδ).1 (lt_of_le_of_lt (le_max_right _ _) hN)
  have grow (t : ℕ) (hnt : N ≤ t) : μ * t ≤ ((t / d * m : ℕ) : ℝ) := by
    have hnt' : (N : ℝ) ≤ t := by exact_mod_cast hnt
    have h₁ := hNδ.le.trans (mul_le_mul_of_nonneg_right hnt' hδ.le)
    have hfloor : t ≤ d * (t / d) + d := by
      have := Nat.mod_add_div t d
      have := Nat.mod_lt t hd
      omega
    have hfloor' : (t : ℝ) ≤ (d : ℝ) * (t / d : ℕ) + d := by exact_mod_cast hfloor
    have h₂ := mul_le_mul_of_nonneg_right hfloor' (Nat.cast_nonneg (α := ℝ) m)
    push_cast
    apply le_of_mul_le_mul_left (a := (d : ℝ)) _ hd'
    nlinarith only [h₁, h₂]
  have iter (k : ℕ) : ∃ t : ℕ, N ≤ t ∧
      (N : ℝ) * μ ^ k ≤ t ∧ F t (((N : ℝ) * A) * L ^ k) := by
    induction k with
    | zero => exact ⟨N, le_rfl, by simp, by simpa using seed N⟩
    | succ k ih =>
      obtain ⟨t, hnt, hmass, hF⟩ := ih
      have hg := grow t hnt
      have ht' : (t : ℝ) ≤ ((t / d * m : ℕ) : ℝ) :=
        (le_mul_of_one_le_left (Nat.cast_nonneg t) hμ).trans hg
      refine ⟨t / d * m, hnt.trans (by exact_mod_cast ht'), ?_, ?_⟩
      · rw [pow_succ]
        calc
          _ = μ * ((N : ℝ) * μ ^ k) := by ring
          _ ≤ μ * t := mul_le_mul_of_nonneg_left hmass (by linarith)
          _ ≤ _ := hg
      · simpa only [pow_succ, ← mul_assoc] using
          step t _ (mul_nonneg (mul_nonneg hN0.le hA) (pow_nonneg hL'.le k)) hF
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C * ((N : ℝ) * A) ^ 2 / N)
    ((one_lt_div hL2).2 hlo)
  rw [div_pow] at hk
  have hcross := (div_lt_div_iff₀ hN0 (pow_pos hL2 k)).1 hk
  obtain ⟨t, _, ht, hF⟩ := iter k
  refine ⟨t, _, mul_nonneg (mul_nonneg hN0.le hA) (pow_nonneg hL'.le k), hF, ?_⟩
  have hs : (L ^ k) ^ 2 = (L ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]
  calc
    _ = (C * ((N : ℝ) * A) ^ 2) * (L ^ 2) ^ k := by rw [mul_pow, hs]; ring
    _ < μ ^ k * N := hcross
    _ ≤ t := by simpa only [mul_comm (μ ^ k)] using ht



end Problem
