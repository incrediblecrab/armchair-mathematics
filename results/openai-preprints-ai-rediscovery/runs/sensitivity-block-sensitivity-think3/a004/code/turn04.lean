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

namespace MixedGuardPacking

private theorem diff_count {α : Type} [DecidableEq α] {S T : Finset α}
    (h : T ⊆ S) : (S \ T).card + T.card = S.card := by
  have hd : Disjoint (S \ T) T :=
    Finset.disjoint_left.mpr fun _ hi => (Finset.mem_sdiff.mp hi).2
  rw [← Finset.card_union_of_disjoint hd]
  have hu : S \ T ∪ T = S := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    specialize @h i
    tauto
  rw [hu]

private theorem eq_of_small {I : Type} [DecidableEq I] {S : Finset I}
    (hs : S.card ≤ 1) {a b : I} (ha : a ∈ S) (hb : b ∈ S) : a = b := by
  by_contra hn
  have sub : ({a,b} : Finset I) ⊆ S := by
    intro t ht
    rcases Finset.mem_insert.mp ht with e | h
    · exact e.symm ▸ ha
    · exact (Finset.mem_singleton.mp h).symm ▸ hb
  have h := Finset.card_le_card sub
  simp [hn] at h
  omega

private theorem thin {J : Type} [DecidableEq J]
    (V : Finset J) (E : Finset (J × J))
    (ok : ∀ p ∈ E, p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ p.2) :
    ∃ T ⊆ V, (∀ p ∈ E, p.1 ∈ T → p.2 ∉ T) ∧
      2 * V.card ≤ 3 * T.card + E.card := by
  classical
  let X := E.image Prod.fst
  let Y := E.image Prod.snd
  have hx {p : J × J} (hp : p ∈ E) : p.1 ∈ X := Finset.mem_image_of_mem _ hp
  have hy {p : J × J} (hp : p ∈ E) : p.2 ∈ Y := Finset.mem_image_of_mem _ hp
  have xs : X ⊆ V := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    exact (ok p hp).1
  have ys : Y ⊆ V := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    exact (ok p hp).2.1
  by_cases hd : Disjoint X Y
  · have total : X.card + Y.card ≤ V.card := by
      rw [← Finset.card_union_of_disjoint hd]
      exact Finset.card_le_card (Finset.union_subset xs ys)
    by_cases small : X.card ≤ Y.card
    · refine ⟨V \ X, Finset.sdiff_subset, ?_, ?_⟩
      · intro p hp h1
        exact False.elim ((Finset.mem_sdiff.mp h1).2 (hx hp))
      · have d := diff_count xs
        have c : X.card ≤ E.card := Finset.card_image_le
        omega
    · refine ⟨V \ Y, Finset.sdiff_subset, ?_, ?_⟩
      · intro p hp _ h2
        exact (Finset.mem_sdiff.mp h2).2 (hy hp)
      · have d := diff_count ys
        have c : Y.card ≤ E.card := Finset.card_image_le
        omega
  · obtain ⟨v, hvx, hvy⟩ := Finset.not_disjoint_iff.mp hd
    have hv := xs hvx
    obtain ⟨p, hp, hpv⟩ := Finset.mem_image.mp hvx
    obtain ⟨q, hq, hqv⟩ := Finset.mem_image.mp hvy
    have hpq : p ≠ q := by
      rintro rfl
      exact (ok p hp).2.2 (hpv.trans hqv.symm)
    let H := E.filter fun t => t.1 = v ∨ t.2 = v
    have hH : H ⊆ E := Finset.filter_subset _ _
    have htwo : 2 ≤ H.card := by
      have hs : ({p, q} : Finset (J × J)) ⊆ H := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact Finset.mem_filter.mpr ⟨hp, Or.inl hpv⟩
        · have e := Finset.mem_singleton.mp ht
          subst t
          exact Finset.mem_filter.mpr ⟨hq, Or.inr hqv⟩
      simpa [hpq] using Finset.card_le_card hs
    have rem (t : J × J) (ht : t ∈ E \ H) :
        t.1 ∈ V.erase v ∧ t.2 ∈ V.erase v ∧ t.1 ≠ t.2 := by
      obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp ht
      obtain ⟨h1, h2, h12⟩ := ok t he
      exact ⟨Finset.mem_erase.mpr
          ⟨fun e => hn (Finset.mem_filter.mpr ⟨he, Or.inl e⟩), h1⟩,
        Finset.mem_erase.mpr
          ⟨fun e => hn (Finset.mem_filter.mpr ⟨he, Or.inr e⟩), h2⟩, h12⟩
    have dec := Finset.card_erase_add_one hv
    obtain ⟨T, hT, hind, hc⟩ := thin (V.erase v) (E \ H) rem
    refine ⟨T, hT.trans (Finset.erase_subset _ _), ?_, ?_⟩
    · intro t ht h1 h2
      have n1 := (Finset.mem_erase.mp (hT h1)).1
      have n2 := (Finset.mem_erase.mp (hT h2)).1
      have hn : t ∉ H := fun h =>
        ((Finset.mem_filter.mp h).2).elim n1 n2
      exact hind t (Finset.mem_sdiff.mpr ⟨ht, hn⟩) h1 h2
    · have he := diff_count hH
      omega
termination_by V.card
decreasing_by omega

private theorem oriented {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    (g : Finset I → Bool) (V : Finset J) (B N R : J → Finset I) (k : ℕ)
    (zero : g ∅ = false)
    (cap : ∀ z, g z = false →
      (Finset.univ.filter fun t => t ∉ z ∧ g (insert t z) = true).card ≤ k)
    (disj : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → Disjoint (B i) (B j))
    (own : ∀ i ∈ V, Disjoint (B i) (N i))
    (cert : ∀ i ∈ V, ∀ z, B i ⊆ z → Disjoint z (N i) → g z = true)
    (sub : ∀ i ∈ V, R i ⊆ B i)
    (one : ∀ i ∈ V, (B i \ R i).card ≤ 1) :
    2 * V.card ≤ 3 * k + ∑ i ∈ V, (N i ∩ V.biUnion R).card := by
  classical
  let D (i : J) := V.filter fun j => (N i ∩ R j).Nonempty
  let E := V.biUnion fun i => ({i} : Finset J) ×ˢ D i
  have edge (i j : J) : (i,j) ∈ E ↔ i ∈ V ∧ j ∈ D i := by
    constructor
    · intro h
      obtain ⟨l, hl, hp⟩ := Finset.mem_biUnion.mp h
      obtain ⟨he, hd⟩ := Finset.mem_product.mp hp
      have e : i = l := Finset.mem_singleton.mp he
      subst l
      exact ⟨hl,hd⟩
    · rintro ⟨hi,hj⟩
      exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_product.mpr
        ⟨Finset.mem_singleton_self _,hj⟩⟩
  have ok (p : J × J) (hp : p ∈ E) : p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ p.2 := by
    obtain ⟨i,j⟩ := p
    obtain ⟨hi,ht⟩ := (edge i j).mp hp
    obtain ⟨hj,t,h⟩ := Finset.mem_filter.mp ht
    refine ⟨hi,hj,?_⟩
    change i ≠ j
    intro e
    subst j
    exact Finset.disjoint_left.mp (own i hi) (sub i hi (Finset.mem_inter.mp h).2)
      (Finset.mem_inter.mp h).1
  have counts (i : J) : (D i).card ≤ (N i ∩ V.biUnion R).card := by
    let Q := N i ∩ V.biUnion R
    have hit (j : ↥(D i)) : ∃ u : ↥Q, u.val ∈ R j.val := by
      obtain ⟨hj,t,ht⟩ := Finset.mem_filter.mp j.property
      obtain ⟨hn,hr⟩ := Finset.mem_inter.mp ht
      exact ⟨⟨t,Finset.mem_inter.mpr ⟨hn,Finset.mem_biUnion.mpr ⟨j.val,hj,hr⟩⟩⟩,hr⟩
    choose f hf using hit
    have inj : Function.Injective f := by
      intro j l he
      apply Subtype.ext
      by_contra hn
      have hj := (Finset.mem_filter.mp j.property).1
      have hl := (Finset.mem_filter.mp l.property).1
      have e : (f j).val = (f l).val := congrArg Subtype.val he
      exact Finset.disjoint_left.mp (disj _ hj _ hl hn)
        (sub _ hj (hf j)) (e.symm ▸ sub _ hl (hf l))
    simpa [Q] using Fintype.card_le_of_injective f inj
  have ec : E.card ≤ ∑ i ∈ V, (N i ∩ V.biUnion R).card := by
    calc
      _ ≤ ∑ i ∈ V, (({i} : Finset J) ×ˢ D i).card := Finset.card_biUnion_le
      _ = ∑ i ∈ V, (D i).card := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => counts i
  obtain ⟨T,hT,ind,ht⟩ := thin V E ok
  let U := Finset.univ \ T.biUnion N
  let F := U.powerset.filter fun z => g z = false
  have non : F.Nonempty := ⟨∅,Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),zero⟩⟩
  obtain ⟨z,hz,hm⟩ := Finset.exists_max_image F Finset.card non
  obtain ⟨hu',hz0⟩ := Finset.mem_filter.mp hz
  have hu := Finset.mem_powerset.mp hu'
  have avoid (j) (hj : j ∈ T) : Disjoint z (N j) := by
    apply Finset.disjoint_left.mpr
    intro t ht' hn
    exact (Finset.mem_sdiff.mp (hu ht')).2 (Finset.mem_biUnion.mpr ⟨j,hj,hn⟩)
  let A := Finset.univ.filter fun t => t ∉ z ∧ g (insert t z) = true
  have hit (j : ↥T) : ∃ t : ↥A, t.val ∈ B j.val := by
    let i := j.val
    have hi : i ∈ T := j.property
    have hv := hT hi
    by_cases hr : R i ⊆ z
    · have nb : ¬ B i ⊆ z := by
        intro h
        have eqn := cert i hv z h (avoid i hi)
        simp [hz0] at eqn
      obtain ⟨t,htB,htz⟩ := Finset.not_subset.mp nb
      have only : B i ⊆ insert t z := by
        intro l hl
        by_cases hlz : l ∈ z
        · exact Finset.mem_insert_of_mem hlz
        · have e : l = t := eq_of_small (one i hv)
            (Finset.mem_sdiff.mpr ⟨hl,fun h => hlz (hr h)⟩)
            (Finset.mem_sdiff.mpr ⟨htB,fun h => htz (hr h)⟩)
          exact Finset.mem_insert.mpr (Or.inl e)
      have hd : Disjoint (insert t z) (N i) := by
        apply Finset.disjoint_left.mpr
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact Finset.disjoint_left.mp (own i hv) htB
        · exact Finset.disjoint_left.mp (avoid i hi) hl
      exact ⟨⟨t,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,htz,cert i hv _ only hd⟩⟩,htB⟩
    · obtain ⟨t,htr,htz⟩ := Finset.not_subset.mp hr
      have tu : t ∈ U := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
        intro h
        obtain ⟨l,hl,hn⟩ := Finset.mem_biUnion.mp h
        exact ind (l,i) ((edge l i).mpr ⟨hT hl,Finset.mem_filter.mpr
          ⟨hv,t,Finset.mem_inter.mpr ⟨hn,htr⟩⟩⟩) hl hi
      have yes : g (insert t z) = true := by
        cases he : g (insert t z) with
        | true => rfl
        | false =>
          have hf : insert t z ∈ F := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨tu,hu⟩),he⟩
          have ineq := hm _ hf
          simp [htz] at ineq
      exact ⟨⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,htz,yes⟩⟩,sub i hv htr⟩
  choose f hf using hit
  have inj : Function.Injective f := by
    intro j l he
    apply Subtype.ext
    by_contra hn
    have e : (f j).val = (f l).val := congrArg Subtype.val he
    exact Finset.disjoint_left.mp (disj _ (hT j.property) _ (hT l.property) hn)
      (hf j) (e.symm ▸ hf l)
  have size : T.card ≤ A.card := by simpa using Fintype.card_le_of_injective f inj
  have tk := size.trans (cap z hz0)
  omega

-- Guarded pairs appear in both passes, with opposite protected endpoints.
-- Unguarded blocks appear in just one pass, with every coordinate protected.
-- Thus even a guard aimed at a large block is charged at most once.
theorem guarded_pairs_and_free_blocks {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    (g : Finset I → Bool) (V : Finset J) (B N : J → Finset I) (k : ℕ)
    (zero : g ∅ = false)
    (cap : ∀ z, g z = false →
      (Finset.univ.filter fun t => t ∉ z ∧ g (insert t z) = true).card ≤ k)
    (disj : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → Disjoint (B i) (B j))
    (own : ∀ i ∈ V, Disjoint (B i) (N i))
    (cert : ∀ i ∈ V, ∀ z, B i ⊆ z → Disjoint z (N i) → g z = true)
    (cost : ∀ i ∈ V, N i ≠ ∅ → (B i).card = 2 ∧ (N i).card ≤ 2) :
    V.card ≤ 3 * k := by
  classical
  let P := V.filter fun j => N j ≠ ∅
  have pv : P ⊆ V := Finset.filter_subset _ _
  have pc (i) (hi : i ∈ P) := cost i (pv hi) (Finset.mem_filter.mp hi).2
  have live (i) (hi : i ∈ P) : (B i).Nonempty :=
    Finset.card_pos.mp (by rw [(pc i hi).1]; decide)
  let R (i : J) := if h : i ∈ P then {(live i h).choose} else B i
  let S (i : J) := B i \ R i
  have rs (i : J) : R i ⊆ B i := by
    by_cases h : i ∈ P
    · simpa only [R,dif_pos h,Finset.singleton_subset_iff] using (live i h).choose_spec
    · simp [R,h]
  have rc (i) (hi : i ∈ P) : (R i).card = 1 := by simp [R,hi]
  have first := oriented g V B N R k zero cap disj own cert (fun i _ => rs i) (by
    intro i hi
    by_cases h : i ∈ P
    · have d := diff_count (rs i)
      have c := rc i h
      have b := (pc i h).1
      omega
    · simp [R,h])
  have second := oriented g P B N S k zero cap
    (fun i hi j hj => disj i (pv hi) j (pv hj)) (fun i hi => own i (pv hi))
    (fun i hi => cert i (pv hi)) (fun _ _ => Finset.sdiff_subset) (by
      intro i hi
      have sub : B i \ S i ⊆ R i := by
        intro t ht
        obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp ht
        by_contra h
        exact hn (Finset.mem_sdiff.mpr ⟨hb,h⟩)
      simpa only [rc i hi] using Finset.card_le_card sub)
  let U := V.biUnion R
  let W := P.biUnion S
  have sep : Disjoint U W := by
    apply Finset.disjoint_left.mpr
    intro t ht hw
    obtain ⟨i,hi,hr⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨j,hj,hs⟩ := Finset.mem_biUnion.mp hw
    have hsd := Finset.mem_sdiff.mp hs
    by_cases e : i = j
    · subst j
      exact hsd.2 hr
    · exact Finset.disjoint_left.mp (disj i hi j (pv hj) e) (rs i hr) hsd.1
  have cut : (∑ i ∈ P, (N i ∩ U).card) = ∑ i ∈ V, (N i ∩ U).card := by
    apply Finset.sum_subset pv
    intro i hi hn
    have e : N i = ∅ := by
      by_contra ne
      exact hn (Finset.mem_filter.mpr ⟨hi,ne⟩)
    simp [e]
  have both : (∑ i ∈ P, (N i ∩ U).card) + (∑ i ∈ P, (N i ∩ W).card) ≤
      2 * P.card := by
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _i ∈ P, 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have d : Disjoint (N i ∩ U) (N i ∩ W) := Finset.disjoint_left.mpr
          fun _ ht hw => Finset.disjoint_left.mp sep (Finset.mem_inter.mp ht).2
            (Finset.mem_inter.mp hw).2
        rw [← Finset.card_union_of_disjoint d]
        exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
          Finset.inter_subset_left)).trans (pc i hi).2
      _ = _ := by simp [Nat.mul_comm]
  change 2 * V.card ≤ 3 * k + ∑ i ∈ V, (N i ∩ U).card at first
  change 2 * P.card ≤ 3 * k + ∑ i ∈ P, (N i ∩ W).card at second
  rw [← cut] at first
  omega

-- At (L,q) = (3,2), no integral violation at the empty input can
-- consist entirely of nonsingleton minimal blocks, even of mixed sizes.
theorem budget_three_two_nonsingletons {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    (g : Finset I → Bool) (V : Finset J) (B : J → Finset I)
    (zero : g ∅ = false)
    (low : ∀ z, g z = false →
      (Finset.univ.filter fun i => i ∉ z ∧ g (insert i z) = true).card +
      2 * (z.filter fun i => g (z.erase i) = true).card ≤ 3)
    (high : ∀ z, g z = true →
      (Finset.univ.filter fun i => g (insert i z) = false).card +
      2 * (z.filter fun i => g (z.erase i) = false).card ≤ 6)
    (disj : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → Disjoint (B i) (B j))
    (large : ∀ i ∈ V, 2 ≤ (B i).card)
    (yes : ∀ i ∈ V, g (B i) = true)
    (minimal : ∀ i ∈ V, ∀ t ∈ B i, g ((B i).erase t) = false) :
    V.card ≤ 9 := by
  classical
  have square (z : Finset I) (i j : I) (hi : g (insert i z) = true)
      (hj : g (insert j z) = true) : g (insert i (insert j z)) = true := by
    by_cases e : i = j
    · subst j
      simpa using hi
    by_cases h1 : i ∈ z
    · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h1)]
      exact hj
    by_cases h2 : j ∈ z
    · rwa [Finset.insert_eq_of_mem h2]
    let t := insert i (insert j z)
    change g t = true
    cases he : g t with
    | true => rfl
    | false =>
      have c := low t he
      let F := t.filter fun l => g (t.erase l) = true
      have fc : F.card ≤ 1 := by dsimp only [F]; omega
      have ei : t.erase i = insert j z := by simp [t,e,h1]
      have ej : t.erase j = insert i z := by
        change (insert i (insert j z)).erase j = _
        rw [Finset.insert_comm i j]
        simp [Ne.symm e,h2]
      exact False.elim (e (eq_of_small fc
        (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,ei.symm ▸ hj⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          ej.symm ▸ hi⟩)))
  have grow (T : Finset I) : ∀ A : Finset I, g A = true →
      (∀ t ∈ T, g (insert t A) = true) → g (A ∪ T) = true := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert t T _ ih =>
      intro A _ h
      have e : A ∪ insert t T = insert t A ∪ T := by ext l; simp
      rw [e]
      apply ih _ (h t (Finset.mem_insert_self _ _))
      intro l hl
      exact square A l t (h l (Finset.mem_insert_of_mem hl)) (h t (Finset.mem_insert_self _ _))
  let N (i : J) := Finset.univ.filter fun t => g (insert t (B i)) = false
  apply guarded_pairs_and_free_blocks g V B N 3 zero _ disj
  · intro i hi
    apply Finset.disjoint_left.mpr
    intro t ht hn
    have h := (Finset.mem_filter.mp hn).2
    change g (insert t (B i)) = false at h
    simp [Finset.insert_eq_of_mem ht,yes i hi] at h
  · intro i hi z sub hd
    have h := grow z (B i) (yes i hi) (by
      intro t ht
      cases he : g (insert t (B i)) with
      | true => rfl
      | false => exact False.elim (Finset.disjoint_left.mp hd ht
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)))
    simpa only [Finset.union_eq_right.mpr sub] using h
  · intro i hi ne
    have h := high (B i) (yes i hi)
    have allD : ((B i).filter fun t => g ((B i).erase t) = false) = B i := by
      ext t
      exact ⟨fun ht => (Finset.mem_filter.mp ht).1,
        fun ht => Finset.mem_filter.mpr ⟨ht,minimal i hi t ht⟩⟩
    rw [allD] at h
    change (N i).card + 2 * (B i).card ≤ 6 at h
    have p := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)
    have l := large i hi
    omega
  · intro z hz
    have h := low z hz
    omega

end MixedGuardPacking



end Problem
