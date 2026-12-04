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

namespace CertEnergy

def clash {I J : Type} (A N : J → Finset I) (i j : J) : Prop :=
  ¬ Disjoint (A i) (A j) ∨ ¬ Disjoint (A i) (N j) ∨ ¬ Disjoint (A j) (N i)

private theorem symm_clash {I J : Type} {A N : J → Finset I} {i j : J}
    (h : clash A N i j) : clash A N j i := by
  rcases h with h | h | h
  · exact Or.inl (fun hd => h hd.symm)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

-- Greedy weighted independence: charge a deleted neighbor j by w(j)/D(j),
-- selecting a vertex of least D among those still present.
private theorem extract_set {J : Type} (R : J → J → Prop) [DecidableRel R]
    (sym : ∀ i j, R i j → R j i) (w D : J → ℝ) (S : Finset J)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hd : ∀ i ∈ S, 0 < D i)
    (hr : ∀ i ∈ S, R i i)
    (hb : ∀ i ∈ S, (∑ j ∈ S.filter (R i), w j) ≤ D i) :
    ∃ T ⊆ S, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ R i j) ∧
      (∑ j ∈ S, w j / D j) ≤ (T.card : ℝ) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S D hne
      let K := S.filter (R i)
      let U := S \ K
      have hKS : K ⊆ S := Finset.filter_subset _ _
      have hUS : U ⊆ S := Finset.sdiff_subset
      have hiK : i ∈ K := Finset.mem_filter.mpr ⟨hi, hr i hi⟩
      have hiU : i ∉ U := fun h => (Finset.mem_sdiff.mp h).2 hiK
      have hlt : U ⊂ S := lt_of_le_not_ge hUS (fun h => hiU (h hi))
      have hbudget (a : J) (ha : a ∈ U) :
          (∑ j ∈ U.filter (R a), w j) ≤ D a := by
        apply le_trans _ (hb a (hUS ha))
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨hjU, hjR⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨hUS hjU, hjR⟩
        · intro j hj _
          exact hw j (Finset.mem_filter.mp hj).1
      obtain ⟨T, hTU, ht, hweight⟩ := ih U hlt
        (fun a ha => hw a (hUS ha)) (fun a ha => hd a (hUS ha))
        (fun a ha => hr a (hUS ha)) hbudget
      have hnew (j : J) (hj : j ∈ T) : ¬ R i j := by
        obtain ⟨hjS, hjK⟩ := Finset.mem_sdiff.mp (hTU hj)
        exact fun hh => hjK (Finset.mem_filter.mpr ⟨hjS, hh⟩)
      have hiT : i ∉ T := fun h => hiU (hTU h)
      have hK : (∑ j ∈ K, w j / D j) ≤ 1 := by
        calc
          _ ≤ ∑ j ∈ K, w j / D i := by
            apply Finset.sum_le_sum
            intro j hj
            exact div_le_div_of_nonneg_left (hw j (hKS hj)) (hd i hi) (hmin j (hKS hj))
          _ = (∑ j ∈ K, w j) / D i := by rw [Finset.sum_div]
          _ ≤ 1 := (div_le_one (hd i hi)).mpr (hb i hi)
      refine ⟨insert i T, Finset.insert_subset hi (hTU.trans hUS), ?_, ?_⟩
      · intro a ha b hbb hab
        rcases Finset.mem_insert.mp ha with rfl | ha <;>
          rcases Finset.mem_insert.mp hbb with rfl | hbb
        · exact (hab rfl).elim
        · exact hnew _ hbb
        · exact fun h => hnew _ ha (sym _ _ h)
        · exact ht _ ha _ hbb hab
      · have hsplit : (∑ j ∈ U, w j / D j) + (∑ j ∈ K, w j / D j) =
            ∑ j ∈ S, w j / D j := Finset.sum_sdiff hKS
        rw [Finset.card_insert_of_notMem hiT, Nat.cast_add, Nat.cast_one, ← hsplit]
        exact add_le_add hweight hK
    · have he := Finset.not_nonempty_iff_eq_empty.mp hne
      subst S
      exact ⟨∅, by simp, by simp, by simp⟩

private theorem flip_add {I : Type} (x : I → Bool) (H : Finset I)
    {t : I} (ht : t ∉ H) : flip (flip x H) {t} = flip x (insert t H) := by
  classical
  funext j
  by_cases hj : j = t
  · subst j
    simp [flip, ht]
  · simp [flip, hj]

-- A clash-free family of certificates gives distinct sensitive directions at
-- one common rejecting point, even when the certificate widths differ.
private theorem realize {I J : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (A N : J → Finset I) (T : Finset J)
    (hself : ∀ j ∈ T, Disjoint (A j) (N j))
    (hind : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ clash A N i j)
    (hterm : ∀ j ∈ T, ∀ H : Finset I, A j ⊆ H → Disjoint H (N j) →
      f (flip x H) ≠ f x) :
    ∃ y, f y = f x ∧ T.card ≤ sensitivityAt f y := by
  classical
  let U := T.biUnion A
  let F := U.powerset.filter fun H => f (flip x H) = f x
  have he : (∅ : Finset I) ∈ F := by
    have hx : flip x ∅ = x := by funext j; simp [flip]
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [hx]⟩
  obtain ⟨H, hH, hmax⟩ := Finset.exists_max_image F Finset.card ⟨_, he⟩
  obtain ⟨hpow, hval⟩ := Finset.mem_filter.mp hH
  have hHU := Finset.mem_powerset.mp hpow
  have hneg (j : J) (hj : j ∈ T) : Disjoint H (N j) := by
    apply Finset.disjoint_left.mpr
    intro t ht hn
    obtain ⟨i, hi, hti⟩ := Finset.mem_biUnion.mp (hHU ht)
    by_cases hij : i = j
    · subst i
      exact Finset.disjoint_left.mp (hself j hj) hti hn
    · apply hind i hi j hj hij
      exact Or.inr (Or.inl (fun hh => Finset.disjoint_left.mp hh hti hn))
  have miss (j : ↥T) : ∃ t ∈ A j, t ∉ H := by
    by_contra! h
    exact hterm j j.property H (fun t ht => h t ht) (hneg j j.property) hval
  let pick (j : ↥T) := Classical.choose (miss j)
  have hpk (j : ↥T) : pick j ∈ A j ∧ pick j ∉ H := Classical.choose_spec (miss j)
  let Y := Finset.univ.filter fun t => f (flip (flip x H) {t}) ≠ f (flip x H)
  have hy (j : ↥T) : pick j ∈ Y := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [flip_add x H (hpk j).2, hval]
    intro h
    have hu : pick j ∈ U := Finset.mem_biUnion.mpr ⟨j, j.property, (hpk j).1⟩
    have hf : insert (pick j) H ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hu hHU), h⟩
    have hle := hmax _ hf
    rw [Finset.card_insert_of_notMem (hpk j).2] at hle
    omega
  let g (j : ↥T) : ↥Y := ⟨pick j, hy j⟩
  have hinj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    by_contra hn
    have hp : pick a = pick b := congrArg Subtype.val hab
    apply hind a a.property b b.property hn
    apply Or.inl
    intro hd
    exact Finset.disjoint_left.mp hd (hpk a).1 (hp ▸ (hpk b).1)
  refine ⟨flip x H, hval, ?_⟩
  change T.card ≤ Y.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hinj

-- No coordinate-load normalization is needed. The denominator is the exact
-- conflicting mass, not a uniform upper bound on the width of a certificate.
theorem fractional_certificate_conflicts {I J : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (A N : J → Finset I)
    (S : Finset J) (w : J → ℝ) (hw : ∀ i ∈ S, 0 < w i)
    (ha : ∀ i ∈ S, (A i).Nonempty)
    (hd : ∀ i ∈ S, Disjoint (A i) (N i))
    (hc : ∀ i ∈ S, ∀ H : Finset I, A i ⊆ H → Disjoint H (N i) →
      f (flip x H) ≠ f x) :
    ∃ y, f y = f x ∧
      (∑ i ∈ S, w i / (∑ j ∈ S.filter (clash A N i), w j)) ≤
        (sensitivityAt f y : ℝ) := by
  classical
  let D (i : J) := ∑ j ∈ S.filter (clash A N i), w j
  have hrefl (i : J) (hi : i ∈ S) : clash A N i i := by
    obtain ⟨t, ht⟩ := ha i hi
    exact Or.inl (fun h => Finset.disjoint_left.mp h ht ht)
  have hpos (i : J) (hi : i ∈ S) : 0 < D i := by
    apply lt_of_lt_of_le (hw i hi)
    apply Finset.single_le_sum
    · intro j hj
      exact (hw j (Finset.mem_filter.mp hj).1).le
    · exact Finset.mem_filter.mpr ⟨hi, hrefl i hi⟩
  obtain ⟨T, hTS, ht, hcount⟩ := extract_set (clash A N)
    (fun _ _ h => symm_clash h) w D S (fun i hi => (hw i hi).le)
    hpos hrefl (fun _ _ => le_rfl)
  obtain ⟨y, hy, hsize⟩ := realize f x A N T (fun i hi => hd i (hTS hi))
    ht (fun i hi => hc i (hTS hi))
  exact ⟨y, hy, hcount.trans (by exact_mod_cast hsize)⟩

end CertEnergy



end Problem
