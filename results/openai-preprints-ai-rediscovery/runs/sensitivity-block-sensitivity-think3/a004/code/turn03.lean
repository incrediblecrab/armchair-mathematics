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

namespace GuardedPairs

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

private theorem refit {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    (g : Finset I → Bool) (k : ℕ) (T : Finset J) (a b : J → I)
    (N : J → Finset I) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (zero : g ∅ = false)
    (cap : ∀ z, g z = false →
      (Finset.univ.filter fun i => i ∉ z ∧ g (insert i z) = true).card ≤ k)
    (safe : ∀ i ∈ T, ∀ j ∈ T, a j ∉ N i)
    (own : ∀ j ∈ T, b j ∉ N j)
    (cert : ∀ j ∈ T, ∀ z, a j ∈ z → b j ∈ z → Disjoint z (N j) → g z = true) :
    T.card ≤ k := by
  classical
  let U := Finset.univ \ T.biUnion N
  let D := U.powerset.filter fun z => g z = false
  have hD : D.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), zero⟩⟩
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image D Finset.card hD
  obtain ⟨hzU', hfalse⟩ := Finset.mem_filter.mp hz
  have hzU := Finset.mem_powerset.mp hzU'
  have avoid (j) (hj : j ∈ T) : Disjoint z (N j) := by
    apply Finset.disjoint_left.mpr
    intro i hi hn
    exact (Finset.mem_sdiff.mp (hzU hi)).2 (Finset.mem_biUnion.mpr ⟨j, hj, hn⟩)
  let S := Finset.univ.filter fun i => i ∉ z ∧ g (insert i z) = true
  have hit (j : ↥T) : ∃ t : ↥S, t.val = a j.val ∨ t.val = b j.val := by
    let i := j.val
    have hi : i ∈ T := j.property
    by_cases haz : a i ∈ z
    · have nb : b i ∉ z := by
        intro h
        have eqn := cert i hi z haz h (avoid i hi)
        simp [hfalse] at eqn
      have ds : Disjoint (insert (b i) z) (N i) := by
        apply Finset.disjoint_left.mpr
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact own i hi
        · exact Finset.disjoint_left.mp (avoid i hi) ht
      have yes := cert i hi (insert (b i) z) (Finset.mem_insert_of_mem haz)
        (Finset.mem_insert_self _ _) ds
      exact ⟨⟨b i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, nb, yes⟩⟩, Or.inr rfl⟩
    · have hu : a i ∈ U := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        intro h
        obtain ⟨l, hl, hn⟩ := Finset.mem_biUnion.mp h
        exact safe l hl i hi hn
      have yes : g (insert (a i) z) = true := by
        cases he : g (insert (a i) z) with
        | true => rfl
        | false =>
          have hd : insert (a i) z ∈ D := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hu, hzU⟩), he⟩
          have h := hmax _ hd
          simp [haz] at h
      exact ⟨⟨a i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haz, yes⟩⟩, Or.inl rfl⟩
  choose t ht using hit
  have inj : Function.Injective t := by
    intro i j eqn
    have e : (t i).val = (t j).val := congrArg Subtype.val eqn
    apply Subtype.ext
    rcases ht i with h | h <;> rcases ht j with h' | h' <;> rw [h, h'] at e
    · exact ha e
    · exact False.elim (hab _ _ e)
    · exact False.elim (hab _ _ e.symm)
    · exact hb e
  have c : T.card ≤ S.card := by simpa using Fintype.card_le_of_injective t inj
  exact c.trans (cap z hfalse)

theorem two_guard_pairs_bound {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    (g : Finset I → Bool) (V : Finset J) (a b : J → I) (k : ℕ)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (zero : g ∅ = false)
    (square : ∀ (z : Finset I) (i j : I), g (insert i z) = true →
      g (insert j z) = true → g (insert i (insert j z)) = true)
    (cap : ∀ z, g z = false →
      (Finset.univ.filter fun i => i ∉ z ∧ g (insert i z) = true).card ≤ k)
    (yes : ∀ j ∈ V, g {a j, b j} = true)
    (guards : ∀ j ∈ V,
      (Finset.univ.filter fun i => g (insert i {a j, b j}) = false).card ≤ 2) :
    V.card ≤ 3 * k := by
  classical
  let N (j : J) := Finset.univ.filter fun i => g (insert i {a j, b j}) = false
  have ownA (j) (hj : j ∈ V) : a j ∉ N j := by simp [N, yes j hj]
  have ownB (j) (hj : j ∈ V) : b j ∉ N j := by
    have h : b j ∈ ({a j, b j} : Finset I) := by simp
    simp [N, Finset.insert_eq_of_mem h, yes j hj]
  have grow (T : Finset I) : ∀ A : Finset I, g A = true →
      (∀ i ∈ T, g (insert i A) = true) → g (A ∪ T) = true := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T _ ih =>
      intro A _ h
      have e : A ∪ insert i T = insert i A ∪ T := by
        ext t
        simp <;> tauto
      rw [e]
      apply ih _ (h i (Finset.mem_insert_self _ _))
      intro j hj
      exact square A j i (h j (Finset.mem_insert_of_mem hj)) (h i (Finset.mem_insert_self _ _))
  have cert (j) (hj : j ∈ V) (z : Finset I) (h1 : a j ∈ z) (h2 : b j ∈ z)
      (hd : Disjoint z (N j)) : g z = true := by
    have ss : ({a j, b j} : Finset I) ⊆ z := by
      intro i hi
      rcases Finset.mem_insert.mp hi with e | h
      · exact e.symm ▸ h1
      · exact (Finset.mem_singleton.mp h).symm ▸ h2
    have h := grow z {a j, b j} (yes j hj) (by
      intro i hi
      cases he : g (insert i {a j, b j}) with
      | true => rfl
      | false =>
        exact False.elim (Finset.disjoint_left.mp hd hi
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)))
    simpa only [Finset.union_eq_right.mpr ss] using h
  let targets (u : J → I) (i : J) := V.filter fun j => u j ∈ N i
  let E (u : J → I) := V.biUnion fun i => ({i} : Finset J) ×ˢ targets u i
  have edge (u : J → I) (i j : J) :
      (i,j) ∈ E u ↔ i ∈ V ∧ j ∈ V ∧ u j ∈ N i := by
    constructor
    · intro h
      obtain ⟨l, hl, hp⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hil, hj⟩ := Finset.mem_product.mp hp
      have e : i = l := Finset.mem_singleton.mp hil
      subst l
      exact ⟨hl, Finset.mem_filter.mp hj⟩
    · rintro ⟨hi, hj, hn⟩
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_product.mpr
        ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr ⟨hj, hn⟩⟩⟩
  have bound (u : J → I) : (E u).card ≤ ∑ i ∈ V, (targets u i).card := by
    calc
      _ ≤ ∑ i ∈ V, (({i} : Finset J) ×ˢ targets u i).card := by
        apply Finset.card_biUnion_le
      _ = _ := by simp
  have per (i) (hi : i ∈ V) : (targets a i).card + (targets b i).card ≤ 2 := by
    let X := (targets a i).image a
    let Y := (targets b i).image b
    have hd : Disjoint X Y := by
      apply Finset.disjoint_left.mpr
      intro z hx hy
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨s, _, e⟩ := Finset.mem_image.mp hy
      exact hab r s e.symm
    have sub (u : J → I) : (targets u i).image u ⊆ N i := by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      exact (Finset.mem_filter.mp hj).2
    have h := Finset.card_le_card (Finset.union_subset (sub a) (sub b))
    change (X ∪ Y).card ≤ (N i).card at h
    have ca : X.card = (targets a i).card := Finset.card_image_of_injective _ ha
    have cb : Y.card = (targets b i).card := Finset.card_image_of_injective _ hb
    rw [Finset.card_union_of_disjoint hd, ca, cb] at h
    exact h.trans (guards i hi)
  have both : (E a).card + (E b).card ≤ 2 * V.card := by
    calc
      _ ≤ _ := add_le_add (bound a) (bound b)
      _ = ∑ i ∈ V, ((targets a i).card + (targets b i).card) := Finset.sum_add_distrib.symm
      _ ≤ ∑ _i ∈ V, 2 := Finset.sum_le_sum per
      _ = _ := by simp [Nat.mul_comm]
  have oriented (u v : J → I) (hu : Function.Injective u) (hv : Function.Injective v)
      (huv : ∀ i j, u i ≠ v j) (nou : ∀ i ∈ V, u i ∉ N i)
      (nov : ∀ i ∈ V, v i ∉ N i)
      (hc : ∀ j ∈ V, ∀ z, u j ∈ z → v j ∈ z → Disjoint z (N j) → g z = true) :
      2 * V.card ≤ 3 * k + (E u).card := by
    have ok (p : J × J) (hp : p ∈ E u) :
        p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ p.2 := by
      obtain ⟨i,j⟩ := p
      obtain ⟨hi,hj,hn⟩ := (edge u i j).mp hp
      refine ⟨hi, hj, ?_⟩
      change i ≠ j
      intro e
      exact nou i hi (e.symm ▸ hn)
    obtain ⟨T,hT,ind,hsize⟩ := thin V (E u) ok
    have safe (i) (hi : i ∈ T) (j) (hj : j ∈ T) : u j ∉ N i := by
      intro h
      exact ind (i,j) ((edge u i j).mpr ⟨hT hi,hT hj,h⟩) hi hj
    have tk := refit g k T u v N hu hv huv zero cap safe
      (fun j hj => nov j (hT hj)) (fun j hj => hc j (hT hj))
    omega
  have first := oriented a b ha hb hab ownA ownB cert
  have second := oriented b a hb ha (fun i j e => hab j i e.symm) ownB ownA
    (fun j hj z h1 h2 => cert j hj z h2 h1)
  omega

-- On the far side of a guard, a whole face has an accepting neighbor in
-- its guard direction. At budget (L,q) = (3,2), a rejecting point there
-- can have only one accepting addition. The entire face is then either
-- rejecting or a conjunction, not an arbitrary monotone function.
theorem guard_slice_principal {I : Type} [DecidableEq I]
    (g : Finset I → Bool) (A D : Finset I) (i : I) (k : ℕ)
    (hAD : Disjoint A D) (hiD : i ∉ D)
    (face : ∀ S ⊆ D, g (A ∪ S) = true)
    (square : ∀ z j l, g (insert j z) = true → g (insert l z) = true →
      g (insert j (insert l z)) = true)
    (one : ∀ z r j l, g z = true → g (insert r z) = false →
      g (insert j (insert r z)) = true → g (insert l (insert r z)) = true → j = l)
    (rank : ∀ z, g z = true → (z.filter fun j => g (z.erase j) = false).card ≤ k) :
    (∀ S ⊆ D, g (insert i (A ∪ S)) = false) ∨
    ∃ C ⊆ D, C.card ≤ k ∧ ∀ S ⊆ D,
      (g (insert i (A ∪ S)) = true ↔ C ⊆ S) := by
  classical
  let h (S : Finset I) := g (insert i (A ∪ S))
  have ui (S : Finset I) (j : I) : A ∪ insert j S = insert j (A ∪ S) := by
    ext t
    simp <;> tauto
  have step (S : Finset I) (j : I) (hd : insert j S ⊆ D) (hs : h S = true) :
      h (insert j S) = true := by
    have hj := face (insert j S) hd
    rw [ui] at hj
    simpa only [h, ui] using square (A ∪ S) i j hs hj
  have up (T : Finset I) (S : Finset I) :
      S ∪ T ⊆ D → h S = true → h (S ∪ T) = true := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T _ ih =>
      intro hd hs
      have eqn : S ∪ insert j T = insert j (S ∪ T) := by ext t; simp <;> tauto
      rw [eqn] at hd ⊢
      exact step _ _ hd (ih ((Finset.subset_insert _ _).trans hd) hs)
  have mono {S T : Finset I} (hst : S ⊆ T) (ht : T ⊆ D) (hs : h S = true) :
      h T = true := by
    have eqn := Finset.union_eq_right.mpr hst
    simpa only [eqn] using up T S (by simpa only [eqn] using ht) hs
  by_cases top : h D = true
  · right
    let C := D.filter fun j => h (D.erase j) = false
    have hCD : C ⊆ D := Finset.filter_subset _ _
    have char (S : Finset I) (hSD : S ⊆ D) : h S = true ↔ C ⊆ S := by
      constructor
      · intro hs j hj
        by_contra hn
        have sub : S ⊆ D.erase j := by
          intro l hl
          exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hl), hSD hl⟩
        have yes := mono sub (Finset.erase_subset _ _) hs
        have no := (Finset.mem_filter.mp hj).2
        change h (D.erase j) = false at no
        simp [yes] at no
      · intro hCS
        cases hs : h S with
        | true => rfl
        | false =>
          let F := D.powerset.filter fun z => S ⊆ z ∧ h z = false
          have hf : F.Nonempty := ⟨S, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hSD, Finset.Subset.refl _, hs⟩⟩
          obtain ⟨z, hz, hm⟩ := Finset.exists_max_image F Finset.card hf
          obtain ⟨hzp, hSz, hn⟩ := Finset.mem_filter.mp hz
          have hzd := Finset.mem_powerset.mp hzp
          have nd : ¬ D ⊆ z := by
            intro hd
            have e : z = D := Finset.Subset.antisymm hzd hd
            simp [e, top] at hn
          obtain ⟨j, hjD, hjz⟩ := Finset.not_subset.mp nd
          have add (l : I) (hl : l ∈ D) (hlz : l ∉ z) : h (insert l z) = true := by
            cases he : h (insert l z) with
            | true => rfl
            | false =>
              have mem : insert l z ∈ F := Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hl, hzd⟩),
                  hSz.trans (Finset.subset_insert _ _), he⟩
              have ineq := hm _ mem
              simp [hlz] at ineq
          have side (l : I) (hl : l ∈ D) (hlz : l ∉ z) :
              g (insert l (insert i (A ∪ z))) = true := by
            have v := add l hl hlz
            change g (insert i (A ∪ insert l z)) = true at v
            rw [ui, Finset.insert_comm i l] at v
            exact v
          have eqn : D.erase j = z := by
            ext l
            constructor
            · intro hl
              obtain ⟨hne, hld⟩ := Finset.mem_erase.mp hl
              by_contra hlz
              exact hne (one (A ∪ z) i l j (face z hzd) hn
                (side l hld hlz) (side j hjD hjz))
            · intro hl
              exact Finset.mem_erase.mpr ⟨fun e => hjz (e ▸ hl), hzd hl⟩
          have hjC : j ∈ C := Finset.mem_filter.mpr ⟨hjD, eqn.symm ▸ hn⟩
          exact False.elim (hjz (hSz (hCS hjC)))
    refine ⟨C, hCD, ?_, char⟩
    let M := insert i (A ∪ C)
    have yes : g M = true := (char C hCD).mpr (Finset.Subset.refl _)
    have charge : C ⊆ M.filter fun j => g (M.erase j) = false := by
      intro j hj
      have hd := hCD hj
      have hja : j ∉ A := fun ha => Finset.disjoint_left.mp hAD ha hd
      have hij : i ≠ j := fun e => hiD (e.symm ▸ hd)
      have es : M.erase j = insert i (A ∪ C.erase j) := by
        ext t
        simp only [M, Finset.mem_erase, Finset.mem_insert, Finset.mem_union]
        grind
      have no : h (C.erase j) = false := by
        cases he : h (C.erase j) with
        | false => rfl
        | true =>
          have sub := (char _ ((Finset.erase_subset _ _).trans hCD)).mp he
          exact False.elim (Finset.notMem_erase j C (sub hj))
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hj),
        by rw [es]; exact no⟩
    exact (Finset.card_le_card charge).trans (rank M yes)
  · left
    intro S hSD
    cases hs : h S with
    | false => exact hs
    | true => exact False.elim (top (mono hSD (Finset.Subset.refl _) hs))

end GuardedPairs



end Problem
