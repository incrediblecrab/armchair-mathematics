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

namespace TrianglePacking

local notation "R₁₀" => Real.sqrt 10

/-- Ratio `p/q` permits weighted sensitivity at most three for every
    rejecting and accepting crossing-count pattern permitted at `r`. -/
def Menu (r : ℝ) (p q : ℕ) : Prop :=
  (∀ a b : ℕ, (a : ℝ) + r * b < R₁₀ → q * a + p * b ≤ 3 * q) ∧
  (∀ a b : ℕ, (a : ℝ) + r * b < r * R₁₀ → q * a + p * b ≤ 3 * p)

private theorem accept_mono {a b r z R : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hz : r ≤ z) (h : a + r * b < r * R) : a + z * b < z * R := by
  have hg : 0 < R - b := by
    by_contra! hn
    nlinarith only [ha, h, mul_nonpos_of_nonneg_of_nonpos hr hn]
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hz) hg.le]

private theorem grid_high {r : ℝ} (hr : 1 ≤ r) (hmax : r ≤ R₁₀) :
    Menu r 1 1 ∨ Menu r 3 2 ∨ Menu r 2 1 ∨ Menu r 3 1 := by
  have hs : R₁₀ ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ R₁₀ := Real.sqrt_nonneg _
  have h3 : 3 ≤ R₁₀ := by nlinarith
  have hu : R₁₀ < 19 / 6 := by nlinarith
  have hr0 : 0 ≤ r := by linarith
  by_cases h₁ : r ≤ 5 / 4
  · left
    constructor
    · intro a b h
      have hh : (a : ℝ) + b < 4 := by
        nlinarith only [h, hu, mul_nonneg (sub_nonneg.mpr hr)
          (show 0 ≤ (b : ℝ) by positivity)]
      have hn : a + b < 4 := by exact_mod_cast hh
      omega
    · intro a b h
      have hm := accept_mono (show 0 ≤ (a : ℝ) by positivity) hr0 h₁ h
      have hh : (a : ℝ) + b < 4 := by
        linarith [show 0 ≤ (b : ℝ) by positivity]
      have hn : a + b < 4 := by exact_mod_cast hh
      omega
  by_cases h₂ : r ≤ R₁₀ / 2
  · right; left
    constructor
    · intro a b h
      have hz : 0 ≤ r - 5 / 4 := by linarith
      have hh : 4 * (a : ℝ) + 5 * b < 13 := by
        nlinarith only [h, hu, mul_nonneg hz (show 0 ≤ (b : ℝ) by positivity)]
      have hn : 4 * a + 5 * b < 13 := by exact_mod_cast hh
      have hb : b ≤ 2 := by omega
      interval_cases b <;> omega
    · intro a b h
      have hm := accept_mono (show 0 ≤ (a : ℝ) by positivity) hr0 h₂ h
      have hh : 2 * (a : ℝ) + 3 * b < 10 := by
        nlinarith only [hm, hs, mul_nonneg (sub_nonneg.mpr h3)
          (show 0 ≤ (b : ℝ) by positivity)]
      have hn : 2 * a + 3 * b < 10 := by exact_mod_cast hh
      omega
  by_cases h₃ : r ≤ 11 / 5
  · right; right; left
    constructor
    · intro a b h
      have hz : 0 ≤ r - R₁₀ / 2 := by linarith
      have h4 : 0 ≤ 4 - R₁₀ := by linarith
      have hh : (a : ℝ) + 2 * b < 4 := by
        by_contra! hn
        nlinarith only [h, mul_le_mul_of_nonneg_left hn hpos,
          mul_nonneg hz (show 0 ≤ (b : ℝ) by positivity),
          mul_nonneg h4 (show 0 ≤ (a : ℝ) by positivity)]
      have hn : a + 2 * b < 4 := by exact_mod_cast hh
      omega
    · intro a b h
      have hm := accept_mono (show 0 ≤ (a : ℝ) by positivity) hr0 h₃ h
      have hh : (a : ℝ) + 2 * b < 7 := by
        linarith [show 0 ≤ (b : ℝ) by positivity]
      have hn : a + 2 * b < 7 := by exact_mod_cast hh
      omega
  · right; right; right
    constructor
    · intro a b h
      have hz : 0 ≤ r - 11 / 5 := by linarith
      have hh : 5 * (a : ℝ) + 11 * b < 16 := by
        nlinarith only [h, hu, mul_nonneg hz (show 0 ≤ (b : ℝ) by positivity)]
      have hn : 5 * a + 11 * b < 16 := by exact_mod_cast hh
      have hb : b ≤ 1 := by omega
      interval_cases b <;> omega
    · intro a b h
      have hm := accept_mono (show 0 ≤ (a : ℝ) by positivity) hr0 hmax h
      have hh : (a : ℝ) + 3 * b < 10 := by
        nlinarith only [hm, hs, mul_nonneg (sub_nonneg.mpr h3)
          (show 0 ≤ (b : ℝ) by positivity)]
      have hn : a + 3 * b < 10 := by exact_mod_cast hh
      omega

private theorem invert_menu {r : ℝ} (hr : 0 < r) {p q : ℕ}
    (H : Menu r⁻¹ p q) : Menu r q p := by
  constructor
  · intro a b h
    have hm := mul_lt_mul_of_pos_left h (inv_pos.mpr hr)
    simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at hm
    exact (Nat.add_comm _ _).trans_le (H.2 b a (by linarith))
  · intro a b h
    have hm := mul_lt_mul_of_pos_left h (inv_pos.mpr hr)
    simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at hm
    exact (Nat.add_comm _ _).trans_le (H.1 b a (by linarith))

/-- The seven menus suffice even with threshold `sqrt 10` rather than
    `sqrt (19/2)`. The ratio bounds follow from a single decreasing edge. -/
theorem seven_menus {r : ℝ} (hr : 0 < r) (hlo : 1 ≤ r * R₁₀) (hhi : r ≤ R₁₀) :
    Menu r 1 3 ∨ Menu r 1 2 ∨ Menu r 2 3 ∨ Menu r 1 1 ∨
    Menu r 3 2 ∨ Menu r 2 1 ∨ Menu r 3 1 := by
  by_cases h : 1 ≤ r
  · rcases grid_high h hhi with H | H | H | H <;> tauto
  · have h₁ : 1 ≤ r⁻¹ := by
      rw [← one_div, le_div_iff₀ hr]
      linarith
    have h₂ : r⁻¹ ≤ R₁₀ := by
      rw [← one_div, div_le_iff₀ hr]
      linarith [mul_comm r R₁₀]
    rcases grid_high h₁ h₂ with H | H | H | H <;>
      have K := invert_menu hr H <;> tauto

end TrianglePacking



end Problem
