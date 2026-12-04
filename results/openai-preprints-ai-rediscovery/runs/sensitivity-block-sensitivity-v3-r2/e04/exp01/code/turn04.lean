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

open scoped BigOperators

structure ScCubes {J : Type} (T : Type) (g : (J → Bool) → Bool) (v : Bool) where
  fixed : T → Finset J
  val : T → J → Bool
  cover : ∀ z, g z = v ↔ ∃ t, ∀ j ∈ fixed t, z j = val t j
  separated : ∀ t s, t ≠ s →
    2 ≤ ((fixed t ∩ fixed s).filter fun j => val t j ≠ val s j).card

def ScReach {J : Type} (u : J → Bool) (V : Finset J) (z : J → Bool) : Prop :=
  ∀ j, j ∉ V → z j = u j

theorem sc_cube_boundary {J T : Type} {g : (J → Bool) → Bool} {v : Bool}
    (c : ScCubes T g v) (t : T) (z : J → Bool)
    (hz : ∀ j ∈ c.fixed t, z j = c.val t j) (i : J) (hi : i ∈ c.fixed t) :
    g (flip z {i}) ≠ v := by
  classical
  intro he
  obtain ⟨s, hs⟩ := (c.cover _).mp he
  by_cases h : t = s
  · subst s
    have hh := hs i hi
    have hn : !(z i) = z i := by simpa [flip, ← hz i hi] using hh
    cases hv : z i <;> simp [hv] at hn
  · have hsub :
        ((c.fixed t ∩ c.fixed s).filter fun j => c.val t j ≠ c.val s j) ⊆ {i} := by
      intro j hj
      obtain ⟨hm, hne⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjt, hjs⟩ := Finset.mem_inter.mp hm
      by_cases hji : j = i
      · simpa using hji
      · have hh : z j = c.val s j := by simpa [flip, hji] using hs j hjs
        exact False.elim (hne ((hz j hjt).symm.trans hh))
    have hle := Finset.card_le_card hsub
    have hge := c.separated t s h
    simp only [Finset.card_singleton] at hle
    omega

theorem sc_cube_budget {J T : Type} {g : (J → Bool) → Bool} {v : Bool}
    (c : ScCubes T g v) (u : J → Bool) (V : Finset J)
    (w : J → Bool → ℕ) (p : Bool → ℕ)
    (budget : ∀ z, ScReach u V z → ∀ A : Finset J,
      (∀ j ∈ A, g (flip z {j}) ≠ g z) → (∑ j ∈ A, w j (z j)) ≤ p (g z))
    (t : T) (z : J → Bool) (hz : ScReach u V z)
    (ht : ∀ j ∈ c.fixed t, z j = c.val t j) :
    (∑ j ∈ c.fixed t ∩ V, w j (c.val t j)) ≤ p v ∧
      ∀ i ∈ c.fixed t ∩ V, w i (!(c.val t i)) ≤ p (!v) := by
  classical
  let r : J → Bool := fun j => if j ∈ c.fixed t then c.val t j else u j
  have hr (j : J) (hj : j ∈ c.fixed t) : r j = c.val t j := by simp [r, hj]
  have hrV : ScReach u V r := by
    intro j hj
    by_cases hf : j ∈ c.fixed t
    · exact (hr j hf).trans ((ht j hf).symm.trans (hz j hj))
    · simp [r, hf]
  have hgr : g r = v := (c.cover r).mpr ⟨t, hr⟩
  have hdir (i : J) (hi : i ∈ c.fixed t) : g (flip r {i}) ≠ g r := by
    rw [hgr]
    exact sc_cube_boundary c t r hr i hi
  constructor
  · calc
      (∑ j ∈ c.fixed t ∩ V, w j (c.val t j)) =
          ∑ j ∈ c.fixed t ∩ V, w j (r j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hr j (Finset.mem_inter.mp hj).1]
      _ ≤ p (g r) := budget r hrV _ fun i hi => hdir i (Finset.mem_inter.mp hi).1
      _ = p v := congrArg p hgr
  · intro i hi
    obtain ⟨hif, hiV⟩ := Finset.mem_inter.mp hi
    have hy : ScReach u V (flip r {i}) := by
      intro j hj
      have hji : j ≠ i := fun e => hj (e ▸ hiV)
      simpa [flip, hji] using hrV j hj
    have hback : flip (flip r {i}) {i} = r := by
      funext j
      by_cases h : j = i <;> simp [flip, h]
    have hn := sc_cube_boundary c t r hr i hif
    have hval : g (flip r {i}) = !v := by
      revert hn
      cases g (flip r {i}) <;> cases v <;> decide
    have hb := budget (flip r {i}) hy {i} (by
      intro j hj
      obtain rfl : j = i := Finset.mem_singleton.mp hj
      rw [hback]
      exact (hdir i hif).symm)
    simpa [flip, hr i hif, hval] using hb



end Problem
