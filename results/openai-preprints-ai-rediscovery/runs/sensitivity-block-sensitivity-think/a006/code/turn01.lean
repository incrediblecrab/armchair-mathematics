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

namespace PairRefit

open scoped Classical BigOperators

noncomputable def load {I J : Type} [Fintype J]
    (x : I → Bool) (E : J → I → Bool) (i : I) : ℕ :=
  (Finset.univ.filter fun j => E j i ≠ x i).card

/-- Refit an opposite endpoint inside its `(a,b)`-square, pinning `S` to
the proposed new base. -/
def canPin {I : Type} (f : (I → Bool) → Bool) (z e : I → Bool)
    (a b : I) (S : Finset I) : Prop :=
  ∃ v : I → Bool, f v ≠ f z ∧
    (∀ t, t ≠ a → t ≠ b → v t = e t) ∧ ∀ t ∈ S, v t = z t

noncomputable def forced {I J : Type} [Fintype J]
    (f : (I → Bool) → Bool) (z : I → Bool) (E : J → I → Bool)
    (a b t : I) : Finset J :=
  Finset.univ.filter fun j => ¬ canPin f z (E j) a b {t}

noncomputable def flexible {I J : Type} [Fintype J]
    (f : (I → Bool) → Bool) (z : I → Bool) (E : J → I → Bool)
    (a b : I) : Finset J :=
  Finset.univ.filter fun j =>
    canPin f z (E j) a b {a} ∧ canPin f z (E j) a b {b} ∧
      ¬ canPin f z (E j) a b {a, b}

/-- Simultaneous two-coordinate compression, with arbitrary coordinate
capacities. A row forced in both directions is counted twice; a row that
needs one direction but can use either is counted only once. The same
packing satisfies the cut for every pair and every same-color base on
that square. Taking `cap = 1` gives disjoint sensitive blocks; constant
larger capacities allow integer multiplicities. -/
theorem stable_pair_cuts {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x : I → Bool) (initial : J → I → Bool)
    (cap : I → ℕ) (hopp : ∀ j, f (initial j) ≠ f x)
    (hcap : ∀ t, load x initial t ≤ cap t) :
    ∃ (y : I → Bool) (E : J → I → Bool),
      f y = f x ∧ (∀ j, f (E j) ≠ f y) ∧ (∀ t, load y E t ≤ cap t) ∧
      ∀ a b : I, a ≠ b → ∀ z : I → Bool, f z = f y →
        (∀ t, t ≠ a → t ≠ b → z t = y t) →
        (forced f z E a b a).card ≤ cap a →
        (forced f z E a b b).card ≤ cap b →
        load y E a + load y E b ≤
          (forced f z E a b a).card + (forced f z E a b b).card +
            (flexible f z E a b).card := by
  classical
  let feasible (n : ℕ) : Prop :=
    ∃ (y : I → Bool) (E : J → I → Bool), f y = f x ∧
      (∀ j, f (E j) ≠ f y) ∧ (∀ t, load y E t ≤ cap t) ∧
        (∑ t, load y E t) = n
  have hex : ∃ n, feasible n := ⟨_, x, initial, rfl, hopp, hcap, rfl⟩
  obtain ⟨y, E, hy, he, hc, hvol⟩ := (Nat.find_spec hex : feasible (Nat.find hex))
  refine ⟨y, E, hy, he, hc, ?_⟩
  intro a b hab z hz hagree
  let A := forced f z E a b a
  let B := forced f z E a b b
  let F := flexible f z E a b
  change A.card ≤ cap a → B.card ≤ cap b →
    load y E a + load y E b ≤ A.card + B.card + F.card
  intro hA hB
  by_contra! hsmall
  let m := min F.card (cap a - A.card)
  have hm : m ≤ F.card := Nat.min_le_left _ _
  obtain ⟨S, hSF, hSc⟩ := Finset.exists_subset_card_eq hm
  let T := F \ S
  have hTc : T.card = F.card - m := by
    change (F \ S).card = _
    rw [Finset.card_sdiff_of_subset hSF, hSc]
  have hAS : A.card + S.card ≤ cap a := by
    have hm' : m ≤ cap a - A.card := Nat.min_le_right _ _
    omega
  have hBT : B.card + T.card ≤ cap b := by
    have ha := hc a
    have hb := hc b
    rcases le_total F.card (cap a - A.card) with h | h
    · have h' : m = F.card := Nat.min_eq_left h
      omega
    · have h' : m = cap a - A.card := Nat.min_eq_right h
      omega
  have get (j : J) : ∃ v : I → Bool, f v ≠ f z ∧
      (∀ t, t ≠ a → t ≠ b → v t = E j t) ∧
      (j ∉ A ∪ S → v a = z a) ∧ (j ∉ B ∪ T → v b = z b) := by
    by_cases hp : j ∈ A ∪ S
    · by_cases hq : j ∈ B ∪ T
      · exact ⟨E j, by simpa only [hz] using he j, fun _ _ _ => rfl,
          fun hn => (hn hp).elim, fun hn => (hn hq).elim⟩
      · have hn : j ∉ B := fun h => hq (Finset.mem_union_left _ h)
        have hk : canPin f z (E j) a b {b} := by simpa [B, forced] using hn
        obtain ⟨v, hv, ho, hpins⟩ := hk
        exact ⟨v, hv, ho, fun hn => (hn hp).elim, fun _ => hpins b (by simp)⟩
    · have hn : j ∉ A := fun h => hp (Finset.mem_union_left _ h)
      have hka : canPin f z (E j) a b {a} := by simpa [A, forced] using hn
      by_cases hq : j ∈ B ∪ T
      · obtain ⟨v, hv, ho, hpins⟩ := hka
        exact ⟨v, hv, ho, fun _ => hpins a (by simp), fun hn => (hn hq).elim⟩
      · have hn' : j ∉ B := fun h => hq (Finset.mem_union_left _ h)
        have hkb : canPin f z (E j) a b {b} := by simpa [B, forced] using hn'
        have hnf : j ∉ F := by
          intro hj
          by_cases hs : j ∈ S
          · exact hp (Finset.mem_union_right _ hs)
          · exact hq (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hs⟩))
        have hk : canPin f z (E j) a b {a, b} := by
          by_contra h
          exact hnf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hka, hkb, h⟩)
        obtain ⟨v, hv, ho, hpins⟩ := hk
        exact ⟨v, hv, ho, fun _ => hpins a (by simp), fun _ => hpins b (by simp)⟩
  choose V hV hVo hVa hVb using get
  have hout (t : I) (hta : t ≠ a) (htb : t ≠ b) :
      load z V t = load y E t := by
    unfold load
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hVo j t hta htb,
      hagree t hta htb]
  have hla : load z V a ≤ A.card + S.card := by
    calc
      load z V a ≤ (A ∪ S).card := by
        apply Finset.card_le_card
        intro j hj
        by_contra h
        exact (Finset.mem_filter.mp hj).2 (hVa j h)
      _ ≤ _ := Finset.card_union_le _ _
  have hlb : load z V b ≤ B.card + T.card := by
    calc
      load z V b ≤ (B ∪ T).card := by
        apply Finset.card_le_card
        intro j hj
        by_contra h
        exact (Finset.mem_filter.mp hj).2 (hVb j h)
      _ ≤ _ := Finset.card_union_le _ _
  have hcV (t : I) : load z V t ≤ cap t := by
    by_cases h : t = a
    · subst t
      exact hla.trans hAS
    by_cases h' : t = b
    · subst t
      exact hlb.trans hBT
    rw [hout t h h']
    exact hc t
  have hnew : feasible (∑ t, load z V t) :=
    ⟨z, V, hz.trans hy, hV, hcV, rfl⟩
  have hmin : (∑ t, load y E t) ≤ ∑ t, load z V t :=
    hvol.trans_le (Nat.find_min' hex hnew)
  let U : Finset I := (Finset.univ.erase a).erase b
  have hba : b ∈ (Finset.univ : Finset I).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  have decomp (g : I → ℕ) : (∑ t, g t) = (∑ t ∈ U, g t) + g b + g a := by
    dsimp only [U]
    rw [Finset.sum_erase_add _ _ hba, Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  have hrest : (∑ t ∈ U, load z V t) = ∑ t ∈ U, load y E t := by
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_erase.mp ht
    exact hout t (Finset.mem_erase.mp ht'.2).1 ht'.1
  rw [decomp (load y E), decomp (load z V), hrest] at hmin
  omega

end PairRefit



end Problem
