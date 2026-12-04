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

-- library carried over from sensitivity-block-sensitivity-v3-r1

-- from e01/library/l00
abbrev S2Star := ℕ × ℕ × ℕ × ℕ

def s2Edge (v w : ℕ) : Bool :=
  [1, 2, 4, 8, 16, 32].contains (v ^^^ w)

def s2Star (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  decide (v < 64) && s2Edge v a && s2Edge v b && s2Edge v c &&
    (a != b) && (a != c) && (b != c)

def s2Agree (f : ℕ → Bool) (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  (f v == f a) || (f v == f b) || (f v == f c)

private def s2Core : List S2Star := [
  (3,2,1,7), (3,2,1,11), (3,2,1,19), (3,2,1,35),
  (6,7,14,38), (6,4,2,22), (10,11,14,42), (10,8,2,26),
  (12,13,8,4), (12,14,8,4), (12,8,4,28), (12,8,4,44),
  (14,10,6,30), (14,10,6,46), (16,18,20,48), (17,16,21,1),
  (17,19,25,49), (18,19,22,50), (18,19,26,50), (18,16,22,2),
  (20,21,28,52), (20,22,16,4), (20,22,28,52), (21,23,29,53),
  (23,19,31,7), (24,26,16,8), (25,27,29,57), (27,31,19,11),
  (28,29,24,20), (30,31,26,22), (36,37,44,52), (36,38,32,4),
  (37,39,33,45), (39,35,47,7), (45,44,47,13), (46,47,42,38),
  (48,49,32,16), (48,50,32,16), (48,52,32,16), (49,53,57,33)
]

theorem s2_noThreePairs (f : ℕ → Bool)
    (hs : ∀ p : S2Star, s2Star p = true → s2Agree f p = true)
    (hp : f 3 = true ∧ f 12 = true ∧ f 48 = true ∧
          f 1 = false ∧ f 2 = false ∧ f 4 = false ∧
          f 8 = false ∧ f 16 = false ∧ f 32 = false) : False := by
  have valid : s2Core.all s2Star = true := by decide
  have cover : s2Core.all (s2Agree f) = true := by
    exact List.all_eq_true.mpr fun p hp' => hs p (List.all_eq_true.mp valid p hp')
  clear hs valid
  simp only [s2Core, List.all_cons, List.all_nil, s2Agree] at cover
  bv_decide

-- from e02/library/l00
namespace Problem

noncomputable def orbitQueryCell {I : Type} [Fintype I]
    (x : I → Bool) (T : Finset I) (c : Bool) :
    Finset ((I → Bool) → Bool) := by
  classical
  exact Finset.univ.filter fun g =>
    g x = c ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x

theorem orbitQuery_cutoff {I : Type} [Fintype I]
    (s : ℕ) (w : ((I → Bool) → Bool) → ℝ)
    (hw : ∀ g, 0 ≤ w g)
    (budget : ∀ (x : I → Bool) (T : Finset I), T.card = s → ∀ c : Bool,
      (∑ g ∈ orbitQueryCell x T c,
        w g * ((sensitivityAt g x : ℝ) - (s : ℝ))) ≤ 0) :
    ∀ f, 0 < w f → sensitivity f ≤ s := by
  classical
  intro f hf
  unfold sensitivity
  apply Finset.sup_le
  intro x _
  by_contra! hbad
  let U : Finset I := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have hsize : s ≤ U.card := by
    change s ≤ sensitivityAt f x
    exact hbad.le
  obtain ⟨T, hTU, hcard⟩ := Finset.exists_subset_card_eq hsize
  have mem_cell (g : (I → Bool) → Bool) :
      g ∈ orbitQueryCell x T (f x) ↔
        g x = f x ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x := by
    simp only [orbitQueryCell, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfc : f ∈ orbitQueryCell x T (f x) := by
    refine (mem_cell f).mpr ⟨rfl, ?_⟩
    intro i hi
    have hu : i ∈ U := hTU hi
    exact (Finset.mem_filter.mp hu).2
  have hmin (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      s ≤ sensitivityAt g x := by
    rw [← hcard]
    unfold sensitivityAt
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_cell g).mp hg).2 i hi⟩
  have hnon (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      0 ≤ w g * ((sensitivityAt g x : ℝ) - (s : ℝ)) := by
    apply mul_nonneg (hw g) (sub_nonneg.mpr ?_)
    exact_mod_cast hmin g hg
  have hpos : 0 < w f * ((sensitivityAt f x : ℝ) - (s : ℝ)) := by
    apply mul_pos hf (sub_pos.mpr ?_)
    exact_mod_cast hbad
  exact (not_lt_of_ge (budget x T hcard (f x)))
    (lt_of_lt_of_le hpos (Finset.single_le_sum hnon hfc))

end Problem

-- from e04/library/l00
namespace Problem

theorem seven_cycle_budget_contra (p q u v : ℝ)
    (hs : 18 * p ≤ 2) (hp : 18 * (1 - q) ≤ 2)
    (hss : 4 * (q - p) + 15 * (u - p) ≤ 4 * (1 - p))
    (hps : 2 * (q - p) + 15 * (q - v) ≤ 4 * q)
    (hsss : 6 * (v - u) ≤ 4 * (1 - u)) : False := by
  linarith only [hs, hp, hss, hps, hsss]

end Problem

namespace CertificatePacking

noncomputable def neighbors {I J : Type} [Fintype J]
    (B D : J → Finset I) (j : J) : Finset J := by
  classical
  exact Finset.univ.filter fun k =>
    (∃ i ∈ B j, i ∈ B k) ∨
    (∃ i ∈ D j, i ∈ B k) ∨
    (∃ i ∈ D k, i ∈ B j)

private theorem extract_independent {J : Type}
    (N : J → Finset J) (hself : ∀ j, j ∈ N j)
    (hsym : ∀ j k, k ∈ N j → j ∈ N k)
    (w r : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hr : ∀ j, 0 ≤ r j)
    (hbudget : ∀ j, (∑ k ∈ N j, w k) * r j ≤ 1)
    (U : Finset J) :
    ∃ S : Finset J, S ⊆ U ∧
      (∀ j ∈ S, ∀ k ∈ S, j ≠ k → k ∉ N j) ∧
      (∑ j ∈ U, w j * r j) ≤ (S.card : ℝ) := by
  classical
  induction U using Finset.strongInductionOn
  rename_i U ih
  by_cases hU : U.Nonempty
  · obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image U r hU
    let V := U \ N p
    let T := U ∩ N p
    have hVU : V ⊆ U := fun _ h => (Finset.mem_sdiff.mp h).1
    have hpV : p ∉ V := fun h => (Finset.mem_sdiff.mp h).2 (hself p)
    have hlt : V ⊂ U := lt_of_le_of_ne hVU (fun he => hpV (by rwa [he]))
    obtain ⟨S, hSV, hfree, hscore⟩ := ih V hlt
    have hpS : p ∉ S := fun h => hpV (hSV h)
    have hTN : T ⊆ N p := fun _ h => (Finset.mem_inter.mp h).2
    have hmass : (∑ k ∈ T, w k) ≤ ∑ k ∈ N p, w k :=
      Finset.sum_le_sum_of_subset_of_nonneg hTN (fun k _ _ => hw k)
    have hcost : (∑ k ∈ T, w k * r k) ≤ 1 := calc
      _ ≤ ∑ k ∈ T, w k * r p := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left (hmax k (Finset.mem_inter.mp hk).1) (hw k)
      _ = (∑ k ∈ T, w k) * r p := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ k ∈ N p, w k) * r p := mul_le_mul_of_nonneg_right hmass (hr p)
      _ ≤ 1 := hbudget p
    have hd : Disjoint V T := Finset.disjoint_left.mpr fun _ hv ht =>
      (Finset.mem_sdiff.mp hv).2 (hTN ht)
    have hu : V ∪ T = U := by
      ext k
      by_cases hk : k ∈ N p <;> simp [V, T, hk]
    refine ⟨insert p S, ?_, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with he | hs
      · exact he.symm ▸ hp
      · exact hVU (hSV hs)
    · intro j hj k hk hjk
      by_cases hjp : j = p
      · subst j
        have hkS := (Finset.mem_insert.mp hk).resolve_left (Ne.symm hjk)
        exact (Finset.mem_sdiff.mp (hSV hkS)).2
      · have hjS := (Finset.mem_insert.mp hj).resolve_left hjp
        by_cases hkp : k = p
        · subst k
          exact fun h => (Finset.mem_sdiff.mp (hSV hjS)).2 (hsym j p h)
        · exact hfree j hjS k ((Finset.mem_insert.mp hk).resolve_left hkp) hjk
    · calc
        (∑ j ∈ U, w j * r j) =
            (∑ j ∈ V, w j * r j) + ∑ j ∈ T, w j * r j := by
              rw [← Finset.sum_union hd, hu]
        _ ≤ (S.card : ℝ) + 1 := add_le_add hscore hcost
        _ = ((insert p S).card : ℝ) := by simp [hpS]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hU
    subst U
    exact ⟨∅, by simp, by simp, by simp⟩

/-- A weighted certificate-conflict bound retaining the individual closed
neighborhood masses. The entire harmonic sum is witnessed at one input
of the base color. No integrality or uniform congestion assumption is needed. -/
theorem harmonic_certificate_packing {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x : I → Bool)
    (B D : J → Finset I) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hsep : ∀ j, Disjoint (D j) (B j))
    (hcert : ∀ j (Y : Finset I), B j ⊆ Y → Disjoint (D j) Y →
      f (flip x Y) ≠ f x) :
    ∃ y : I → Bool, f y = f x ∧
      (∑ j, w j / (∑ k ∈ neighbors B D j, w k)) ≤ (sensitivityAt f y : ℝ) := by
  classical
  let N := neighbors B D
  have hmem (j k : J) : k ∈ N j ↔
      (∃ i ∈ B j, i ∈ B k) ∨
      (∃ i ∈ D j, i ∈ B k) ∨
      (∃ i ∈ D k, i ∈ B j) := by
    simp [N, neighbors]
  have hzero : flip x (∅ : Finset I) = x := by
    funext i
    simp [flip]
  have hself (j : J) : j ∈ N j := by
    have hb : (B j).Nonempty := by
      by_contra hn
      have he := Finset.not_nonempty_iff_eq_empty.mp hn
      exact hcert j ∅ (by simp [he]) (by simp) (by rw [hzero])
    obtain ⟨i, hi⟩ := hb
    exact (hmem j j).mpr (Or.inl ⟨i, hi, hi⟩)
  have hsym (j k : J) (h : k ∈ N j) : j ∈ N k := by
    apply (hmem k j).mpr
    rcases (hmem j k).mp h with ⟨i, hij, hik⟩ | h | h
    · exact Or.inl ⟨i, hik, hij⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  let M := fun j => ∑ k ∈ N j, w k
  have hM (j : J) : 0 ≤ M j := Finset.sum_nonneg fun k _ => hw k
  have hb (j : J) : (∑ k ∈ N j, w k) * (M j)⁻¹ ≤ 1 := by
    change M j * (M j)⁻¹ ≤ 1
    by_cases he : M j = 0 <;> simp [he]
  obtain ⟨S, _, hfree, hscore⟩ :=
    extract_independent N hself hsym w (fun j => (M j)⁻¹) hw
      (fun j => inv_nonneg.mpr (hM j)) hb Finset.univ
  let U := S.biUnion B
  let F := U.powerset.filter fun Y => f (flip x Y) = f x
  have hF : F.Nonempty := ⟨∅, by simp [F, hzero]⟩
  obtain ⟨Y, hY, hmax⟩ := Finset.exists_max_image F Finset.card hF
  have hYU : Y ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1
  have hcolor : f (flip x Y) = f x := (Finset.mem_filter.mp hY).2
  have hmiss (j : ↥S) : ∃ i, i ∈ B j.val ∧ i ∉ Y := by
    by_contra hn
    have hsub : B j.val ⊆ Y := by
      intro i hi
      by_contra h
      exact hn ⟨i, hi, h⟩
    apply hcert j.val Y hsub _ hcolor
    apply Finset.disjoint_left.mpr
    intro i hi hiY
    obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.mp (hYU hiY)
    by_cases he : j.val = k
    · subst k
      exact Finset.disjoint_left.mp (hsep j.val) hi hik
    · exact hfree j.val j.property k hk he
        ((hmem j.val k).mpr (Or.inr (Or.inl ⟨i, hi, hik⟩)))
  choose a ha hout using hmiss
  let V := Finset.univ.filter fun i => f (flip (flip x Y) {i}) ≠ f (flip x Y)
  have haV (j : ↥S) : a j ∈ V := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro he
    have hstep : flip (flip x Y) {a j} = flip x (insert (a j) Y) := by
      funext i
      by_cases hi : i = a j
      · subst i
        simp [flip, hout j]
      · simp [flip, hi]
    have hm : insert (a j) Y ∈ F := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr ?_, by rw [← hstep, he, hcolor]⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with h | h
      · subst i
        exact Finset.mem_biUnion.mpr ⟨j.val, j.property, ha j⟩
      · exact hYU h
    have hh := hmax (insert (a j) Y) hm
    simpa [hout j] using hh
  let g : ↥S → ↥V := fun j => ⟨a j, haV j⟩
  have hg : Function.Injective g := by
    intro j k he
    apply Subtype.ext
    by_contra hne
    have he' : a j = a k := congrArg (fun t : ↥V => t.val) he
    exact hfree j.val j.property k.val k.property hne
      ((hmem j.val k.val).mpr (Or.inl ⟨a j, ha j, he' ▸ ha k⟩))
  have hcard : S.card ≤ V.card := by
    simpa using Fintype.card_le_of_injective g hg
  refine ⟨flip x Y, hcolor, ?_⟩
  calc
    _ ≤ (S.card : ℝ) := by simpa [div_eq_mul_inv, M, N] using hscore
    _ ≤ (V.card : ℝ) := by exact_mod_cast hcard

end CertificatePacking



end Problem
