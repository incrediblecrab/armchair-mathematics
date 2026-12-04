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

-- from e09/library/l00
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

end SpectralPacking

namespace SyndromePacking

noncomputable def active {I : Type} [Fintype I] (f : (I → Bool) → Bool) : Finset I :=
  Finset.univ.filter fun i => ∃ y, f (flip y {i}) ≠ f y

theorem flip_disjoint_union {I : Type} (x : I → Bool) (A B : Finset I)
    (h : Disjoint A B) : flip x (A ∪ B) = flip (flip x A) B := by
  classical
  funext i
  by_cases ha : i ∈ A
  · have hb : i ∉ B := fun hi => Finset.disjoint_left.mp h ha hi
    simp [flip, ha, hb]
  · by_cases hb : i ∈ B <;> simp [flip, ha, hb]

theorem inactive_flip {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (B : Finset I) (h : ∀ i ∈ B, i ∉ active f) :
    f (flip x B) = f x := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have he : flip x ∅ = x := by funext i; simp [flip]
    rw [he]
  | @insert i B hi ih =>
    have hs : f (flip (flip x B) {i}) = f (flip x B) := by
      by_contra hn
      exact h i (Finset.mem_insert_self _ _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, flip x B, hn⟩)
    have hd : Disjoint B {i} := by simpa using hi
    have hu : insert i B = B ∪ {i} := by ext j; simp [or_comm]
    rw [hu, flip_disjoint_union x B {i} hd, hs]
    exact ih fun j hj => h j (Finset.mem_insert_of_mem hj)

theorem flip_active_inter {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (B : Finset I) : f (flip x B) = f (flip x (B ∩ active f)) := by
  classical
  let T := active f
  have he : B ∩ T ∪ (B \ T) = B := by
    ext j
    by_cases hj : j ∈ T <;> simp [hj]
  have hd : Disjoint (B ∩ T) (B \ T) :=
    Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp h).2
  calc
    _ = f (flip x (B ∩ T ∪ (B \ T))) := by rw [he]
    _ = _ := by
      rw [flip_disjoint_union _ _ _ hd]
      exact inactive_flip f _ _ fun _ h => (Finset.mem_sdiff.mp h).2

theorem disjoint_inter_budget {I : Type} [DecidableEq I]
    (J : Finset (Finset I)) (T : Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B) :
    (∑ B ∈ J, (B ∩ T).card) ≤ T.card := by
  classical
  have he : (J.biUnion fun B => B ∩ T).card = ∑ B ∈ J, (B ∩ T).card := by
    apply Finset.card_biUnion
    intro A hA B hB hne
    exact Finset.disjoint_left.mpr fun _ h h' =>
      Finset.disjoint_left.mp (hd A hA B hB hne) (Finset.mem_inter.mp h).1 (Finset.mem_inter.mp h').1
  rw [← he]
  exact Finset.card_le_card fun i hi => by
    obtain ⟨B, _, hB⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_inter.mp hB).2

theorem packing_active_budget {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (J : Finset (Finset I))
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hs : ∀ B ∈ J, f (flip x B) ≠ f x) :
    2 * J.card ≤ (active f).card + sensitivityAt f x := by
  classical
  let T := active f
  let D := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have hb (B : Finset I) (hm : B ∈ J) : 2 ≤ (B ∩ T).card + (B ∩ D).card := by
    have hne := hs B hm
    rw [flip_active_inter] at hne
    change f (flip x (B ∩ T)) ≠ f x at hne
    by_cases hn : (B ∩ T).Nonempty
    · obtain ⟨i, hi⟩ := hn
      by_cases hc : (B ∩ T).card ≤ 1
      · have he : B ∩ T = {i} := by
          ext j
          constructor
          · intro hj
            exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hc j hj i hi)
          · intro hj
            simpa only [Finset.mem_singleton.mp hj] using hi
        rw [he] at hne
        have hD : i ∈ B ∩ D := Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hi).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
        have hpos := Finset.card_pos.mpr (show (B ∩ D).Nonempty from ⟨i, hD⟩)
        rw [he, Finset.card_singleton]
        omega
      · omega
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      have he₀ : flip x ∅ = x := by funext i; simp [flip]
      exact False.elim (hne (by rw [he, he₀]))
  change 2*J.card ≤ T.card + D.card
  calc
    _ = ∑ _B ∈ J, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ B ∈ J, ((B ∩ T).card + (B ∩ D).card) := Finset.sum_le_sum hb
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add (disjoint_inter_budget J T hd) (disjoint_inter_budget J D hd)

theorem twice_blockSensitivity_le {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    2 * blockSensitivity f ≤ (active f).card + sensitivity f := by
  classical
  obtain ⟨x, _, hx⟩ := (Finset.univ : Finset (I → Bool)).exists_max_image
    (blockSensitivityAt f) Finset.univ_nonempty
  have hx' : blockSensitivity f ≤ blockSensitivityAt f x := Finset.sup_le hx
  let score := fun J : Finset (Finset I) =>
    if (∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ J, B.Nonempty ∧ f (flip x B) ≠ f x) then J.card else 0
  obtain ⟨J, _, hJ⟩ := Finset.univ.exists_max_image score Finset.univ_nonempty
  have hJ' : blockSensitivityAt f x ≤ score J := Finset.sup_le hJ
  have hloc : sensitivityAt f x ≤ sensitivity f :=
    Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)
  dsimp only [score] at hJ'
  split at hJ'
  · rename_i h
    have := packing_active_budget f x J h.1 (fun B hm => (h.2 B hm).2)
    omega
  · omega

end SyndromePacking



end Problem
