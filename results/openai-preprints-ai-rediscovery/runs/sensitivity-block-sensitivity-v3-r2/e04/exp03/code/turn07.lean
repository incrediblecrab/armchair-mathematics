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

theorem sw_orbit_average {X G : Type} [Fintype X] [Fintype G]
    (e : G → Equiv.Perm X)
    (ht : ∀ x y : X, ∃ t : Equiv.Perm G, ∀ g, e (t g) x = e g y)
    (c : X → X → ℝ) :
    (∑ g, (∑ x, c x (e g x)) * (Fintype.card X : ℝ)) =
      ∑ _g : G, ∑ x, ∑ y, c x y := by
  classical
  have hrow (x y : X) : (∑ g, c x (e g x)) = ∑ g, c x (e g y) := calc
    _ = ∑ g, c x (e ((Classical.choose (ht x y)) g) x) :=
      ((Classical.choose (ht x y)).sum_comp (fun g => c x (e g x))).symm
    _ = _ := by simp only [Classical.choose_spec (ht x y)]
  have hid (x : X) :
      (∑ g, c x (e g x)) * (Fintype.card X : ℝ) =
        (Fintype.card G : ℝ) * (∑ y, c x y) := calc
    _ = ∑ _y : X, ∑ g, c x (e g x) := by simp [nsmul_eq_mul, mul_comm]
    _ = ∑ y : X, ∑ g, c x (e g y) :=
      Finset.sum_congr rfl (fun y _ => hrow x y)
    _ = ∑ g, ∑ y, c x (e g y) := Finset.sum_comm
    _ = ∑ _g : G, ∑ y, c x y :=
      Finset.sum_congr rfl (fun g _ => (e g).sum_comp (c x))
    _ = _ := by simp [nsmul_eq_mul]
  calc
    _ = ∑ x, (∑ g, c x (e g x)) * (Fintype.card X : ℝ) := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ x, (Fintype.card G : ℝ) * (∑ y, c x y) :=
      Finset.sum_congr rfl (fun x _ => hid x)
    _ = _ := by rw [← Finset.mul_sum]; simp [nsmul_eq_mul]

theorem sw_orbit_witness {X G : Type} [Fintype X] [Fintype G] [Nonempty G]
    (e : G → Equiv.Perm X)
    (ht : ∀ x y : X, ∃ t : Equiv.Perm G, ∀ g, e (t g) x = e g y)
    (c : X → X → ℝ) :
    ∃ g, (∑ x, ∑ y, c x y) ≤ (∑ x, c x (e g x)) * (Fintype.card X : ℝ) := by
  classical
  by_contra! h
  have hlt : (∑ g, (∑ x, c x (e g x)) * (Fintype.card X : ℝ)) <
      ∑ _g : G, ∑ x, ∑ y, c x y :=
    Finset.sum_lt_sum (fun i _ => (h i).le)
      ⟨Classical.arbitrary G, Finset.mem_univ _, h _⟩
  exact hlt.ne (sw_orbit_average e ht c)

theorem sw_opposite_pairs {X : Type} [Fintype X] (a : X → Bool) :
    (∑ x, ∑ y, if a x ≠ a y then (1 : ℝ) else 0) =
      2 * (∑ x, if a x then (1 : ℝ) else 0) *
        ((Fintype.card X : ℝ) - ∑ x, if a x then (1 : ℝ) else 0) := by
  classical
  let w (x : X) : ℝ := if a x then 1 else 0
  let A := ∑ x, w x
  let n : ℝ := Fintype.card X
  have hj (x y : X) : (if a x ≠ a y then (1 : ℝ) else 0) =
      w x + w y - (2 * w x) * w y := by
    cases hx : a x <;> cases hy : a y <;> norm_num [w, hx, hy]
  have hr (x : X) : (∑ y, if a x ≠ a y then (1 : ℝ) else 0) =
      n * w x + A - (2 * w x) * A := by
    simp only [hj, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n, A]
  change _ = 2 * A * (n - A)
  simp_rw [hr]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  change n * A + n * A - 2 * A * A = _
  ring

#check Equiv.sumCompl
#check Equiv.sumCongr
#check Fintype.card_subtype_compl
#check Finset.mem_map_equiv
#check Finset.map_map
#check Equiv.Perm.mul_apply
#check Equiv.mulRight
#check Fintype.equivOfCardEq



end Problem
