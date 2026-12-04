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

-- from e08/library/l00
namespace MixedCharge

theorem mixed_dimension (h m D G : ℤ)
    (hh : 0 ≤ h) (hh2 : h ≤ 2)
    (hp : 2*m ≤ D+6*h) (hg : h*m ≤ G+3*h)
    (hc : m*(2*D+G) ≤ 3*m^2 + 8*D + 3*G) : m+2*h ≤ 18 := by
  by_contra! hbig
  have hm : 15 ≤ m := by omega
  have h₁ := mul_nonneg (show 0 ≤ 2*m-8 by omega) (show 0 ≤ D+6*h-2*m by omega)
  have h₂ := mul_nonneg (show 0 ≤ m-3 by omega) (show 0 ≤ G+3*h-h*m by omega)
  interval_cases h
  · nlinarith only [hc, h₁, h₂, mul_pos (show 0 < m by omega) (show 0 < m-16 by omega)]
  · nlinarith only [hc, h₁, h₂, mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m-17 by omega)]
  · nlinarith only [hc, h₁, h₂, sq_nonneg (m-15), hm]

end MixedCharge

namespace SpectralPacking

noncomputable def step {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (v : (I → Bool) → ℝ) (x : I → Bool) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => f (flip x {i}) ≠ f x), v (flip x {i})

theorem step_domination {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    {v w : (I → Bool) → ℝ} {a : ℝ} (h : ∀ y, v y ≤ a * w y) (x : I → Bool) :
    step f v x ≤ a * step f w x := by
  classical
  unfold step
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h _

theorem step_one {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    step f (fun _ => 1) x = (sensitivityAt f x : ℝ) := by
  classical
  simp [step, sensitivityAt]

theorem touches_barrier {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    {v w : (I → Bool) → ℝ} {m : ℝ} (hv : ∃ x, 0 < v x) (hw : ∀ x, 0 < w x)
    (hm : ∀ x, m * v x ≤ step f (step f v) x) :
    ∃ x, 0 < v x ∧ m * w x ≤ step f (step f w) x := by
  classical
  obtain ⟨z, hz⟩ := hv
  let D := fun y => v y / w y
  obtain ⟨x, _, hmax⟩ := (Finset.univ : Finset (I → Bool)).exists_max_image D
    ⟨z, Finset.mem_univ z⟩
  have hD : 0 < D x := lt_of_lt_of_le (div_pos hz (hw z)) (hmax z (Finset.mem_univ z))
  have hle (y : I → Bool) : v y ≤ D x * w y :=
    (div_le_iff₀ (hw y)).mp (hmax y (Finset.mem_univ y))
  have he : D x * w x = v x := div_mul_cancel₀ _ (ne_of_gt (hw x))
  refine ⟨x, he ▸ mul_pos hD (hw x), (mul_le_mul_left₀ hD).mp ?_⟩
  calc
    D x * (m * w x) = m * (D x * w x) := by ring
    _ = m * v x := by rw [he]
    _ ≤ step f (step f v) x := hm x
    _ ≤ D x * step f (step f w) x :=
      step_domination f (w := step f w) (fun y => step_domination f hle y) x

theorem certificate_le_sensitivity_sq {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    {v : (I → Bool) → ℝ} {m : ℝ} (hv : ∃ x, 0 < v x)
    (hm : ∀ x, m * v x ≤ step f (step f v) x) :
    m ≤ (sensitivity f : ℝ) ^ 2 := by
  classical
  have hs (x : I → Bool) : (sensitivityAt f x : ℝ) ≤ (sensitivity f : ℝ) := by
    exact_mod_cast (show sensitivityAt f x ≤ sensitivity f from
      Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x))
  have h (y : I → Bool) : step f (fun _ => 1) y ≤ (sensitivity f : ℝ) * 1 := by
    rw [step_one, mul_one]
    exact hs y
  obtain ⟨x, _, hx⟩ := touches_barrier f (w := fun _ => 1) hv (fun _ => zero_lt_one) hm
  calc
    m = m * 1 := (mul_one m).symm
    _ ≤ step f (step f (fun _ => 1)) x := hx
    _ ≤ (sensitivity f : ℝ) * step f (fun _ => 1) x :=
      step_domination f (w := fun _ => 1) h x
    _ ≤ (sensitivity f : ℝ) ^ 2 := by
      rw [step_one, pow_two]
      exact mul_le_mul_of_nonneg_left (hs x) (by positivity)

theorem P_of_block_certificates
    (h : ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
      ∃ v : (Fin n → Bool) → ℝ, (∃ x, 0 < v x) ∧
        ∀ x, (blockSensitivity f : ℝ) * v x ≤ step f (step f v) x) : P := by
  refine ⟨1, ?_⟩
  intro n f
  obtain ⟨v, hv, hm⟩ := h n f
  simpa only [one_mul] using certificate_le_sensitivity_sq f hv hm

-- On a packet component a two-step move chooses one of t ready packets
-- and replaces its leaf by any of the d leaves, including its original leaf.
theorem packet_component_iff (t d : ℕ) [NeZero d] (m : ℝ) :
    (∃ v : (Fin t → Fin d) → ℝ, (∃ x, 0 < v x) ∧
      ∀ x, m * v x ≤ ∑ i : Fin t, ∑ b : Fin d, v (Function.update x i b)) ↔
      m ≤ (t : ℝ) * (d : ℝ) := by
  classical
  constructor
  · rintro ⟨v, ⟨z, hz⟩, hm⟩
    obtain ⟨x, _, hmax⟩ := Finset.univ.exists_max_image v ⟨z, Finset.mem_univ z⟩
    have hx : 0 < v x := lt_of_lt_of_le hz (hmax z (Finset.mem_univ z))
    apply (mul_le_mul_right₀ hx).mp
    calc
      m * v x ≤ _ := hm x
      _ ≤ ∑ _i : Fin t, ∑ _b : Fin d, v x :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ =>
          hmax (Function.update x i b) (Finset.mem_univ _)
      _ = ((t : ℝ) * (d : ℝ)) * v x := by simp [nsmul_eq_mul, mul_assoc]
  · intro hm
    refine ⟨fun _ => 1, ⟨fun _ => 0, zero_lt_one⟩, ?_⟩
    intro x
    simpa [nsmul_eq_mul] using hm

end SpectralPacking



end Problem
