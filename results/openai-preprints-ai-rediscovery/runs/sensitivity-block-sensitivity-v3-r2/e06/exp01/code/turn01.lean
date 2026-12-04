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

private theorem fc31_tight {I : Type*} [Fintype I] (g h : I → ℕ)
    (hle : ∀ i, g i ≤ h i) (hback : (∑ i, h i) ≤ ∑ i, g i)
    (i : I) : g i = h i := by
  classical
  by_contra hn
  have ht : (∑ j, g j) < ∑ j, h j :=
    Finset.sum_lt_sum (fun j _ => hle j)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hle i) hn⟩
  omega

theorem fc31_cover_saturation {X : Type*} [Fintype X]
    (a : Fin 31 → X → ℕ)
    (hcap : ∀ x, (∑ i, a i x) ≤ 4)
    (hw : ∀ i, Fintype.card X ≤ 8 * ∑ x, a i x)
    (hp : Fintype.card X ≤ 8 * ∑ x, ((∑ i, a i x) % 2)) :
    (∀ i, 8 * (∑ x, a i x) = Fintype.card X) ∧
    (8 * (∑ x, ((∑ i, a i x) % 2)) = Fintype.card X) ∧
    ∀ x, (∑ i, a i x) + (∑ i, a i x) % 2 = 4 := by
  classical
  let d (x : X) := ∑ i, a i x
  let w (i : Fin 31) := 8 * ∑ x, a i x
  have hswap : (∑ i, w i) = 8 * ∑ x, d x := by
    change (∑ i, 8 * ∑ x, a i x) = 8 * ∑ x, ∑ i, a i x
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hlo : 31 * Fintype.card X ≤ ∑ i, w i := by
    calc
      _ = ∑ _ : Fin 31, Fintype.card X := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hw i
  have hpt (x : X) : d x + d x % 2 ≤ 4 := by
    have hh : d x ≤ 4 := hcap x
    omega
  have htotal : (∑ x, d x) + (∑ x, d x % 2) ≤ Fintype.card X * 4 := by
    calc
      _ = ∑ x, (d x + d x % 2) := Finset.sum_add_distrib.symm
      _ ≤ ∑ _ : X, (4 : ℕ) := Finset.sum_le_sum fun x _ => hpt x
      _ = _ := by simp [nsmul_eq_mul]
  change Fintype.card X ≤ 8 * ∑ x, d x % 2 at hp
  have hb : (∑ i, w i) ≤ 31 * Fintype.card X := by omega
  have he : Fintype.card X * 4 ≤ (∑ x, d x) + ∑ x, d x % 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact (fc31_tight (fun _ : Fin 31 => Fintype.card X) w hw
      (by simpa [nsmul_eq_mul] using hb) i).symm
  · change 8 * (∑ x, d x % 2) = Fintype.card X
    omega
  · intro x
    exact fc31_tight (fun z => d z + d z % 2) (fun _ : X => 4) hpt
      (by simpa [Finset.sum_add_distrib, nsmul_eq_mul] using he) x

/-
The remote directions give a contradiction without enumerating flats. Join i,j
when D_i D_j f is nonzero. At an i-crossing, every neighbor of i crosses
at exactly one of its two endpoints: leaving the derivative flat toggles
D_i f, and derivatives commute. Thus each degree is at most 2(4-1)=6.

Choose i and three independent columns of its rank-three flat system. These
four coordinates Q contain three graph edges, so at most 4*6-2*3=18
outside coordinates neighbor Q. At least nine are remote. Their derivatives
are invariant under changing Q. For every fixed outside assignment, use the
three basis columns to reach an i-crossing. The two endpoints have five
Q-crossings between them (i twice and each basis direction once), so one
has at least three. Hence the remote count is at most one everywhere,
incompatible with nine derivative supports of density 1/8.
-/
theorem fc31_remote_obstruction {R X : Type*} [Fintype R] [Fintype X]
    [Nonempty X] (a : R → X → ℕ) (hR : 9 ≤ Fintype.card R)
    (hw : ∀ r, Fintype.card X ≤ 8 * ∑ x, a r x)
    (hremote : ∀ x, (∑ r, a r x) ≤ 1) : False := by
  classical
  have hs : Fintype.card R * Fintype.card X ≤ 8 * ∑ x, ∑ r, a r x := by
    calc
      _ = ∑ _ : R, Fintype.card X := by simp [nsmul_eq_mul]
      _ ≤ ∑ r, 8 * ∑ x, a r x := Finset.sum_le_sum fun r _ => hw r
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
  have hu : (∑ x, ∑ r, a r x) ≤ Fintype.card X := by
    calc
      _ ≤ ∑ _ : X, (1 : ℕ) := Finset.sum_le_sum fun x _ => hremote x
      _ = _ := by simp
  have hm := Nat.mul_le_mul_right (Fintype.card X) hR
  have hpos : 0 < Fintype.card X := Fintype.card_pos
  omega



end Problem
