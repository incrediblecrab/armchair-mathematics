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

theorem sc_projection_load {K J : Type} {I : J → Type} [∀ j, Fintype (I j)]
    (D : K → Finset (Sigma I)) (hd : ∀ k l, k ≠ l → Disjoint (D k) (D l))
    (x : Sigma I → Bool) (j : J) (f : (I j → Bool) → Bool) (S : Finset K)
    (hs : ∀ k ∈ S, f (fun i => flip x (D k) ⟨j,i⟩) ≠ f (fun i => x ⟨j,i⟩)) :
    S.card ≤ blockSensitivityAt f (fun i => x ⟨j,i⟩) := by
  classical
  let row : I j → Bool := fun i => x ⟨j,i⟩
  let proj (k : K) : Finset (I j) :=
    Finset.univ.filter fun i => (Sigma.mk j i) ∈ D k
  have hflip (k : K) :
      flip row (proj k) = (fun i => flip x (D k) ⟨j,i⟩) := by
    funext i
    simp [flip, row, proj]
  have hchg (k : K) (hk : k ∈ S) : f (flip row (proj k)) ≠ f row := by
    rw [hflip]
    exact hs k hk
  have hne (k : K) (hk : k ∈ S) : (proj k).Nonempty := by
    by_contra hn
    have hz : proj k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have he : flip row (proj k) = row := by
      funext i
      simp [hz, flip]
    exact hchg k hk (congrArg f he)
  have hdis (k l : K) (hn : k ≠ l) : Disjoint (proj k) (proj l) := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    exact Finset.disjoint_left.mp (hd k l hn) (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hi').2
  have hinj : Set.InjOn proj (↑S : Set K) := by
    intro k hk l _ he
    by_contra hn
    obtain ⟨i, hi⟩ := hne k hk
    exact Finset.disjoint_left.mp (hdis k l hn) hi (he ▸ hi)
  let A := S.image proj
  have hA : (∀ U ∈ A, ∀ V ∈ A, U ≠ V → Disjoint U V) ∧
      (∀ U ∈ A, U.Nonempty ∧ f (flip row U) ≠ f row) := by
    constructor
    · intro U hU V hV hUV
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hV
      exact hdis k l (fun e => hUV (congrArg proj e))
    · intro U hU
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hU
      exact ⟨hne k hk, hchg k hk⟩
  change S.card ≤ blockSensitivityAt f row
  have hcard : A.card = S.card := Finset.card_image_of_injOn hinj
  rw [← hcard]
  unfold blockSensitivityAt
  exact le_trans (by simp only [if_pos hA]; exact le_rfl)
    (Finset.le_sup (b := A) (Finset.mem_univ _))

theorem sc_accepting_charge {K J : Type} [Fintype K] [DecidableEq J]
    (C : K → Finset J) (A : Finset J) (w v : J → ℕ) (p q : ℕ)
    (hit : ∀ k, ∃ j ∈ A, j ∈ C k)
    (load : ∀ j ∈ A, (Finset.univ.filter (fun k => j ∈ C k)).card ≤ w j * v j)
    (neighbor : ∀ j ∈ A, v j ≤ p) (row : (∑ j ∈ A, w j) ≤ q) :
    Fintype.card K ≤ p * q := by
  classical
  let cost (k : K) (j : J) : ℕ := if j ∈ C k then 1 else 0
  have hone (k : K) : 1 ≤ ∑ j ∈ A, cost k j := by
    obtain ⟨i, hi, hci⟩ := hit k
    calc
      1 = cost k i := by simp [cost, hci]
      _ ≤ ∑ j ∈ A, cost k j := Finset.single_le_sum (fun j _ => Nat.zero_le _) hi
  calc
    Fintype.card K = ∑ _k : K, 1 := by simp
    _ ≤ ∑ k : K, ∑ j ∈ A, cost k j := Finset.sum_le_sum fun k _ => hone k
    _ = ∑ j ∈ A, ∑ k : K, cost k j := Finset.sum_comm
    _ ≤ ∑ j ∈ A, w j * p := by
      apply Finset.sum_le_sum
      intro j hj
      have hc : (∑ k : K, cost k j) = (Finset.univ.filter (fun k => j ∈ C k)).card := by
        dsimp only [cost]
        rw [← Finset.sum_filter]
        simp
      rw [hc]
      exact (load j hj).trans (Nat.mul_le_mul_left _ (neighbor j hj))
    _ = p * ∑ j ∈ A, w j := by rw [← Finset.sum_mul, Nat.mul_comm]
    _ ≤ p * q := Nat.mul_le_mul_left _ row



end Problem
