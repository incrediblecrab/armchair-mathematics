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

namespace MenuCycle

variable {I G : Type} [DecidableEq I] [Fintype I] [DecidableEq G]

def yesDir (f : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun k => f (insert k S) = true

def noDir (f : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun k => f (insert k S) = false

def far (g : I → G) (i : I) : Finset I :=
  Finset.univ.filter fun j => g j ≠ g i

def extras (f : Finset I → Bool) (N : I → Finset I) (i : I) : Finset I :=
  yesDir f {i} \ N i

def badRow (f : Finset I → Bool) (N : I → Finset I) (i : I) : Finset I :=
  (N i).biUnion fun k => noDir f {i,k}

theorem swap_pair (i j : I) : ({i,j} : Finset I) = {j,i} := by
  ext k
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem count_transpose (D : I → Finset I) :
    (∑ i : I, (Finset.univ.filter fun j : I => i ∈ D j).card) =
      ∑ i : I, (D i).card := by
  classical
  calc
    _ = ∑ i : I, ∑ j : I, if i ∈ D j then 1 else 0 := by simp
    _ = ∑ j : I, ∑ i : I, if i ∈ D j then 1 else 0 := Finset.sum_comm
    _ = _ := by simp

theorem extras_card (f : Finset I → Bool) (N : I → Finset I)
    (hN : ∀ i, (N i).card = 2)
    (hedge : ∀ i, ∀ k ∈ N i, f {i,k} = true) (i : I) :
    (extras f N i).card = (yesDir f {i}).card - 2 := by
  have hsub : N i ⊆ yesDir f {i} := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (swap_pair i k) ▸ hedge i k hk⟩
  exact (Finset.card_sdiff_of_subset hsub).trans (by rw [hN])

-- Retain the actual spare singleton degrees, not merely their upper bound.
-- Equality in the four-cycle, b=2 estimate then forces a cubic pair graph.
theorem cross_class_charge (f : Finset I → Bool) (N : I → Finset I) (g : I → G)
    (b : ℕ) (hN : ∀ i, (N i).card = 2)
    (hclass : ∀ i, ∀ k ∈ N i, g k = g i)
    (hr : ∀ i j, f {i,j} = false → (yesDir f {i,j}).card ≤ 3)
    (hb : ∀ i, ∀ k ∈ N i, (noDir f {i,k}).card ≤ b) :
    (∑ i : I, (far g i).card) ≤
      (∑ i : I, (extras f N i).card) + Fintype.card I * (4*b) := by
  classical
  let D := badRow f N
  let R := fun i => Finset.univ.filter fun j : I => i ∈ D j
  have hd (i : I) : (D i).card ≤ 2*b := by
    calc
      _ ≤ ∑ k ∈ N i, (noDir f {i,k}).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ N i, b := Finset.sum_le_sum (hb i)
      _ = _ := by simp [hN]
  have hcover (i : I) : far g i ⊆ (extras f N i ∪ D i) ∪ R i := by
    intro j hj
    have hji := (Finset.mem_filter.mp hj).2
    by_cases hD : j ∈ D i
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hD)
    by_cases hR : i ∈ D j
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩)
    have hgood (u v k : I) (hk : k ∈ N u) (hv : v ∉ D u) :
        f (insert v {u,k}) = true := by
      cases he : f (insert v {u,k}) with
      | true => rfl
      | false =>
        exact False.elim (hv (Finset.mem_biUnion.mpr
          ⟨k, hk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩))
    cases he : f {i,j} with
    | true =>
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (swap_pair i j) ▸ he⟩, fun h => hji (hclass i j h)⟩
    | false =>
      have hdis : Disjoint (N i) (N j) := Finset.disjoint_left.mpr
        (fun k hki hkj => hji ((hclass j k hkj).symm.trans (hclass i k hki)))
      have hsub : N i ∪ N j ⊆ yesDir f {i,j} := by
        intro k hk
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp hk with h | h
        · have eq : insert k ({i,j} : Finset I) = insert j {i,k} := by
            ext z
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto
          rw [eq]
          exact hgood i j k h hD
        · have eq : insert k ({i,j} : Finset I) = insert i {j,k} := by
            ext z
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto
          rw [eq]
          exact hgood j i k h hR
      have hh := (Finset.card_le_card hsub).trans (hr i j he)
      rw [Finset.card_union_of_disjoint hdis, hN, hN] at hh
      omega
  have hrow (i : I) :
      (far g i).card ≤ ((extras f N i).card + 2*b) + (R i).card := by
    have h₁ := Finset.card_le_card (hcover i)
    have h₂ := Finset.card_union_le (extras f N i ∪ D i) (R i)
    have h₃ := Finset.card_union_le (extras f N i) (D i)
    have := hd i
    omega
  have hswap : (∑ i : I, (R i).card) = ∑ i : I, (D i).card := count_transpose D
  calc
    _ ≤ ∑ i : I, (((extras f N i).card + 2*b) + (R i).card) :=
      Finset.sum_le_sum (fun i _ => hrow i)
    _ = ((∑ i : I, (extras f N i).card) + ∑ _i : I, 2*b) + ∑ i : I, (D i).card := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswap]
    _ ≤ ((∑ i : I, (extras f N i).card) + ∑ _i : I, 2*b) + ∑ _i : I, 2*b :=
      Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => hd i)) _
    _ = _ := by simp <;> ring

theorem cross_class_bound (f : Finset I → Bool) (N : I → Finset I) (g : I → G)
    (b : ℕ) (hN : ∀ i, (N i).card = 2)
    (hclass : ∀ i, ∀ k ∈ N i, g k = g i)
    (hedge : ∀ i, ∀ k ∈ N i, f {i,k} = true)
    (hs : ∀ i, (yesDir f {i}).card ≤ 3)
    (hr : ∀ i j, f {i,j} = false → (yesDir f {i,j}).card ≤ 3)
    (hb : ∀ i, ∀ k ∈ N i, (noDir f {i,k}).card ≤ b) :
    (∑ i : I, (far g i).card) ≤ Fintype.card I * (1 + 4*b) := by
  have hx (i : I) : (extras f N i).card ≤ 1 := by
    rw [extras_card f N hN hedge]
    have := hs i
    omega
  have htot : (∑ i : I, (extras f N i).card) ≤ Fintype.card I := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ : I => 1) (fun i _ => hx i)
  have hc := cross_class_charge f N g b hN hclass hr hb
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem saturated_rows (f : Finset I → Bool) (N : I → Finset I) (g : I → G)
    (hN : ∀ i, (N i).card = 2)
    (hclass : ∀ i, ∀ k ∈ N i, g k = g i)
    (hedge : ∀ i, ∀ k ∈ N i, f {i,k} = true)
    (hs : ∀ i, (yesDir f {i}).card ≤ 3)
    (hr : ∀ i j, f {i,j} = false → (yesDir f {i,j}).card ≤ 3)
    (hb : ∀ i, ∀ k ∈ N i, (noDir f {i,k}).card ≤ 2)
    (hfar : ∀ i, 9 ≤ (far g i).card) :
    ∀ i, (yesDir f {i}).card = 3 := by
  intro u
  by_contra hn
  have hx (i : I) : (extras f N i).card ≤ 1 := by
    rw [extras_card f N hN hedge]
    have := hs i
    omega
  have hu : (extras f N u).card < 1 := by
    rw [extras_card f N hN hedge]
    have := hs u
    omega
  have hlt : (∑ i : I, (extras f N i).card) < Fintype.card I := by
    simpa using Finset.sum_lt_sum (s := Finset.univ) (g := fun _ : I => 1)
      (fun i _ => hx i) ⟨u, Finset.mem_univ _, hu⟩
  have hlo : Fintype.card I * 9 ≤ ∑ i : I, (far g i).card := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun _ : I => 9) (fun i _ => hfar i)
  have hc := cross_class_charge f N g 2 hN hclass hr hb
  omega

theorem eight_blockers (F : Finset I) (mass : ℝ) (l : I → ℝ)
    (hm : 3 / 2 < mass) (hl : ∀ i ∈ F, mass - 1 ≤ l i)
    (ht : (∑ i ∈ F, l i) ≤ 3 * mass) : F.card ≤ 8 := by
  have hsum := (Finset.sum_le_sum hl).trans ht
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  by_contra! hn
  have hn' : (9 : ℝ) ≤ F.card := by exact_mod_cast (show 9 ≤ F.card by omega)
  have hle := mul_le_mul_of_nonneg_right hn' (show 0 ≤ mass - 1 by linarith)
  linarith

end MenuCycle



end Problem
