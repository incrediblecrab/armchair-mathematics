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

private noncomputable def scStep {I : Type} (y : I → Bool) (i : I) : I → Bool :=
  flip y {i}

private theorem sc_inv {I : Type} (y : I → Bool) (i : I) :
    scStep (scStep y i) i = y := by
  classical
  funext j
  by_cases h : j = i <;> simp [scStep, flip, h]

private theorem sc_comm {I : Type} (y : I → Bool) (i j : I) :
    scStep (scStep y i) j = scStep (scStep y j) i := by
  classical
  funext a
  simp only [scStep, flip, Finset.mem_singleton]
  split_ifs <;> rfl

private theorem sc_bool {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

private theorem sc_neighbor {I : Type} [Fintype I] {g : (I → Bool) → Prop}
    (hex : ∃ z, g z)
    (hone : ∀ z, g z → ∀ i j, ¬ g (scStep z i) → ¬ g (scStep z j) → i = j)
    (y : I → Bool) (hy : ¬ g y) : ∃ i, g (scStep y i) := by
  classical
  let D (z : I → Bool) := Finset.univ.filter fun i => z i ≠ y i
  obtain ⟨w, hw⟩ := hex
  have ex : ∃ n : ℕ, ∃ z, g z ∧ (D z).card = n := ⟨_, w, hw, rfl⟩
  obtain ⟨z, hz, hmin⟩ := Nat.find_spec ex
  have cut {i : I} (hi : i ∈ D z) : ¬ g (scStep z i) := by
    intro hg
    have hzi : z i ≠ y i := (Finset.mem_filter.mp hi).2
    have hd : D (scStep z i) = (D z).erase i := by
      ext j
      by_cases e : j = i
      · subst j
        simp [D, scStep, flip, sc_bool hzi]
      · simp [D, scStep, flip, e]
    have hle : Nat.find ex ≤ (D (scStep z i)).card :=
      Nat.find_min' ex ⟨_, hg, rfl⟩
    rw [hd, Finset.card_erase_of_mem hi] at hle
    have hp : 0 < (D z).card := Finset.card_pos.mpr ⟨_, hi⟩
    omega
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ y i := by
    by_contra! h
    exact hy ((funext h : z = y) ▸ hz)
  have him : i ∈ D z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have he : scStep z i = y := by
    funext j
    by_cases e : j = i
    · subst j
      simp [scStep, flip, sc_bool hi]
    · have eq : z j = y j := by
        by_contra hj
        have hjm : j ∈ D z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        exact e (hone z hz j i (cut hjm) (cut him))
      simpa [scStep, flip, e] using eq
  refine ⟨i, ?_⟩
  rwa [← he, sc_inv]

private theorem sc_charge {I : Type} [Fintype I] {g : (I → Bool) → Prop}
    (hex : ∃ z, g z)
    (hone : ∀ z, g z → ∀ i j, ¬ g (scStep z i) → ¬ g (scStep z j) → i = j) :
    (Finset.univ.filter fun y => ¬ g y).card ≤
      (Finset.univ.filter fun y => g y ∧ ∃ i, ¬ g (scStep y i)).card := by
  classical
  let N := Finset.univ.filter fun y => ¬ g y
  let S := Finset.univ.filter fun y => g y ∧ ∃ i, ¬ g (scStep y i)
  have miss (y : ↥N) : ¬ g y.val := (Finset.mem_filter.mp y.property).2
  have edge (y : ↥N) := sc_neighbor hex hone y.val (miss y)
  let idx (y : ↥N) : I := (edge y).choose
  have hit (y : ↥N) : g (scStep y.val (idx y)) := (edge y).choose_spec
  let F (y : ↥N) : ↥S :=
    ⟨scStep y.val (idx y), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hit y, idx y, by simpa only [sc_inv] using miss y⟩⟩
  have inj : Function.Injective F := by
    intro y z e
    have he : scStep y.val (idx y) = scStep z.val (idx z) := congrArg Subtype.val e
    have hy : ¬ g (scStep (scStep y.val (idx y)) (idx y)) := by
      simpa only [sc_inv] using miss y
    have hz : ¬ g (scStep (scStep y.val (idx y)) (idx z)) := by
      rw [he, sc_inv]
      exact miss z
    have hij := hone _ (hit y) _ _ hy hz
    apply Subtype.ext
    calc
      y.val = scStep (scStep y.val (idx y)) (idx y) := (sc_inv _ _).symm
      _ = scStep (scStep z.val (idx z)) (idx z) := by rw [he, hij]
      _ = z.val := sc_inv _ _
  change N.card ≤ S.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F inj

private theorem sc_no_three {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (z : I → Bool) (hz : sensitivityAt f z ≤ 2)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : f (scStep z i) ≠ f z) (hj : f (scStep z j) ≠ f z)
    (hk : f (scStep z k) ≠ f z) : False := by
  classical
  have sub : ({i, j, k} : Finset I) ⊆
      Finset.univ.filter (fun a => f (scStep z a) ≠ f z) := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with e | e | e <;> subst a <;> assumption
  have h : ({i, j, k} : Finset I).card ≤ 2 := (Finset.card_le_card sub).trans hz
  simp [hij, hik, hjk] at h

private theorem sc_tally {I Y : Type} (C : Finset I) (U : Finset Y)
    (A S : I → Y → Prop) (k : ℕ) (hU : U.Nonempty)
    (ch : ∀ i ∈ C, (U.filter fun y => ¬ A i y).card ≤ (U.filter (S i)).card)
    (ha : ∀ y, (C.filter fun i => A i y).card ≤ k)
    (hs : ∀ y, (C.filter fun i => S i y).card + 1 ≤ k) :
    C.card ≤ 2 * k - 1 := by
  classical
  have budget (i : I) (hi : i ∈ C) :
      U.card ≤ (U.filter (A i)).card + (U.filter (S i)).card := by
    have partition : U.card = (U.filter (A i)).card + (U.filter fun y => ¬ A i y).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : A i y <;> simp [h]
    have h := ch i hi
    omega
  have transpose (p : I → Y → Prop) :
      (∑ i ∈ C, (U.filter (p i)).card) = ∑ y ∈ U, (C.filter fun i => p i y).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have total : C.card * U.card ≤ U.card * (2 * k - 1) := calc
    _ = ∑ _i ∈ C, U.card := by simp
    _ ≤ ∑ i ∈ C, ((U.filter (A i)).card + (U.filter (S i)).card) :=
      Finset.sum_le_sum budget
    _ = ∑ y ∈ U, ((C.filter fun i => A i y).card + (C.filter fun i => S i y).card) := by
      simp only [Finset.sum_add_distrib]
      rw [transpose A, transpose S]
    _ ≤ ∑ _y ∈ U, (2 * k - 1) := by
      apply Finset.sum_le_sum
      intro y _
      have h₁ := ha y
      have h₂ := hs y
      omega
    _ = _ := by simp
  have pos := Finset.card_pos.mpr hU
  rw [Nat.mul_comm U.card (2 * k - 1)] at total
  by_contra! bad
  exact (not_lt_of_ge total) (Nat.mul_lt_mul_of_pos_right bad pos)

set_option maxHeartbeats 3000000 in
theorem certificate_of_opposite_sensitivity_le_two {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (k : ℕ)
    (hsame : ∀ y, f y = f x → sensitivityAt f y ≤ k)
    (hopp : ∀ y, f y ≠ f x → sensitivityAt f y ≤ 2) :
    ∃ C : Finset I, C.card ≤ 2 * k - 1 ∧
      ∀ y : I → Bool, (∀ i ∈ C, y i = x i) → f y = f x := by
  classical
  let cert (C : Finset I) := ∀ y : I → Bool, (∀ i ∈ C, y i = x i) → f y = f x
  have ex : ∃ n : ℕ, ∃ C : Finset I, C.card = n ∧ cert C :=
    ⟨_, Finset.univ, rfl, fun y hy => congrArg f (funext fun i => hy i (Finset.mem_univ i))⟩
  obtain ⟨C, hmin, hc⟩ := Nat.find_spec ex
  refine ⟨C, ?_, hc⟩
  by_contra! bad
  let J := {i : I // i ∉ C}
  let base (y : J → Bool) (i : I) := if h : i ∈ C then x i else y ⟨i, h⟩
  let row (i : I) (y : J → Bool) := scStep (base y) i
  let A (i : I) (y : J → Bool) := f (row i y) ≠ f x
  let S (i : I) (y : J → Bool) := A i y ∧ ∃ t : J, ¬ A i (scStep y t)
  have hbase (y : J → Bool) : f (base y) = f x :=
    hc _ (fun i hi => by simp [base, hi])
  have fixed_ne {i : I} (hi : i ∈ C) (t : J) : i ≠ t.val :=
    fun e => t.property (e ▸ hi)
  have bflip (y : J → Bool) (t : J) : base (scStep y t) = scStep (base y) t.val := by
    funext j
    by_cases hj : j ∈ C
    · simp [base, scStep, flip, hj, fixed_ne hj t]
    · by_cases e : j = t.val
      · subst j
        simp [base, scStep, flip, t.property]
      · have ne : (⟨j, hj⟩ : J) ≠ t := fun h => e (congrArg (fun a : J => a.val) h)
        simp [base, scStep, flip, hj, e, ne]
  have rflip (i : I) (y : J → Bool) (t : J) :
      row i (scStep y t) = scStep (row i y) t.val := by
    change scStep (base (scStep y t)) i = scStep (scStep (base y) i) t.val
    rw [bflip]
    exact sc_comm _ _ _
  have existsA (i : I) (hi : i ∈ C) : ∃ y, A i y := by
    have hn : ¬ cert (C.erase i) := by
      intro he
      have hm : Nat.find ex ≤ (C.erase i).card := Nat.find_min' ex ⟨_, rfl, he⟩
      rw [Finset.card_erase_of_mem hi] at hm
      have hp : 0 < C.card := Finset.card_pos.mpr ⟨_, hi⟩
      omega
    change ¬ (∀ z : I → Bool, (∀ j ∈ C.erase i, z j = x j) → f z = f x) at hn
    push_neg at hn
    obtain ⟨z, hz, hf⟩ := hn
    have zi : z i ≠ x i := by
      intro eq
      apply hf
      apply hc
      intro j hj
      by_cases e : j = i
      · simpa only [e] using eq
      · exact hz j (Finset.mem_erase.mpr ⟨e, hj⟩)
    let y : J → Bool := fun a => z a.val
    have he : row i y = z := by
      funext j
      by_cases e : j = i
      · subst j
        simp [row, base, scStep, flip, hi, sc_bool (Ne.symm zi)]
      · by_cases hj : j ∈ C
        · have eq := hz j (Finset.mem_erase.mpr ⟨e, hj⟩)
          simpa [row, base, scStep, flip, e, hj] using eq.symm
        · simp [row, base, scStep, flip, e, hj, y]
    refine ⟨y, ?_⟩
    change f (row i y) ≠ f x
    rwa [he]
  have back (i : I) (y : J → Bool) (hy : A i y) :
      f (scStep (row i y) i) ≠ f (row i y) := by
    change f (scStep (scStep (base y) i) i) ≠ _
    rw [sc_inv, hbase]
    exact Ne.symm hy
  have side (i : I) (y : J → Bool) (hy : A i y) (t : J)
      (hn : ¬ A i (scStep y t)) : f (scStep (row i y) t.val) ≠ f (row i y) := by
    have he : f (row i (scStep y t)) = f x := not_not.mp hn
    rw [← rflip, he]
    exact Ne.symm hy
  have single (i : I) (hi : i ∈ C) : ∀ y, A i y → ∀ t u : J,
      ¬ A i (scStep y t) → ¬ A i (scStep y u) → t = u := by
    intro y hy t u ht hu
    by_contra htu
    exact sc_no_three f _ (hopp _ hy) (fixed_ne hi t) (fixed_ne hi u)
      (fun e => htu (Subtype.ext e)) (back i y hy) (side i y hy t ht) (side i y hy u hu)
  have active_le (y : J → Bool) : (C.filter fun i => A i y).card ≤ k := by
    refine le_trans ?_ (hsame _ (hbase y))
    unfold sensitivityAt
    apply Finset.card_le_card
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hbase]
    exact (Finset.mem_filter.mp hi).2
  have saturated_le (y : J → Bool) : (C.filter fun i => S i y).card + 1 ≤ k := by
    obtain ⟨l, hl, hn⟩ : ∃ l ∈ C, ¬ A l y := by
      by_contra! hall
      have he : C.filter (fun i => A i y) = C := by
        ext i
        exact ⟨fun h => (Finset.mem_filter.mp h).1,
          fun h => Finset.mem_filter.mpr ⟨h, hall i h⟩⟩
      have h := active_le y
      rw [he] at h
      omega
    have hrow : f (row l y) = f x := not_not.mp hn
    obtain ⟨u, hu⟩ := sc_neighbor (I := J) (g := A l) (existsA l hl) (single l hl) y hn
    let V := C.filter fun i => S i y
    have nin : u.val ∉ V := fun h => u.property (Finset.mem_filter.mp h).1
    have sub : insert u.val V ⊆
        Finset.univ.filter (fun i => f (scStep (row l y) i) ≠ f (row l y)) := by
      intro i him
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp him with e | mem
      · subst i
        rw [← rflip, hrow]
        exact hu
      · obtain ⟨hi, hai, t, ht⟩ := Finset.mem_filter.mp mem
        have hil : i ≠ l := by
          intro e
          subst i
          exact hn hai
        have eq : f (scStep (row i y) l) = f (row i y) := by
          by_contra hd
          exact sc_no_three f _ (hopp _ hai) (fixed_ne hi t) hil (Ne.symm (fixed_ne hl t))
            (back i y hai) (side i y hai t ht) hd
        have swap : scStep (row l y) i = scStep (row i y) l := sc_comm _ _ _
        rw [swap, eq, hrow]
        exact hai
    have bound : (insert u.val V).card ≤ k := (Finset.card_le_card sub).trans (hsame _ hrow)
    simpa [nin] using bound
  let U : Finset (J → Bool) := Finset.univ
  have hU : U.Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  refine (not_lt_of_ge (sc_tally C U A S k hU ?_ ?_ ?_)) bad
  · intro i hi
    have h := sc_charge (I := J) (g := A i) (existsA i hi) (single i hi)
    refine (Finset.card_le_card ?_).trans (h.trans (Finset.card_le_card ?_))
    · intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
    · intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
  · intro y
    refine (Finset.card_le_card ?_).trans (active_le y)
    intro i hi
    exact Finset.mem_filter.mpr (Finset.mem_filter.mp hi)
  · intro y
    refine (Nat.add_le_add_right (Finset.card_le_card ?_) 1).trans (saturated_le y)
    intro i hi
    exact Finset.mem_filter.mpr (Finset.mem_filter.mp hi)

theorem packingWeight_of_opposite_sensitivity_le_two {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (k : ℕ)
    (hsame : ∀ y, f y = f x → sensitivityAt f y ≤ k)
    (hopp : ∀ y, f y ≠ f x → sensitivityAt f y ≤ 2)
    (blocks : Finset (Finset I)) (w : Finset I → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hw : ∀ B ∈ blocks, 0 ≤ w B)
    (hflip : ∀ B ∈ blocks, f (flip x B) ≠ f x)
    (hload : ∀ i : I, (∑ B ∈ blocks, if i ∈ B then w B else 0) ≤ d) :
    (∑ B ∈ blocks, w B) ≤ ((2 * k - 1 : ℕ) : ℝ) * d := by
  classical
  obtain ⟨C, hsize, hc⟩ :=
    certificate_of_opposite_sensitivity_le_two f x k hsame hopp
  have one (B : Finset I) (hB : B ∈ blocks) :
      w B ≤ ∑ j ∈ C, if j ∈ B then w B else 0 := by
    obtain ⟨i, hi, hiB⟩ : ∃ i ∈ C, i ∈ B := by
      by_contra! hn
      exact hflip B hB (hc _ (fun j hj => by simp [flip, hn j hj]))
    calc
      w B = (if i ∈ B then w B else 0) := (if_pos hiB).symm
      _ ≤ _ := by
        apply Finset.single_le_sum ?_ hi
        intro j _
        by_cases h : j ∈ B <;> simp [h, hw B hB]
  calc
    (∑ B ∈ blocks, w B) ≤ ∑ B ∈ blocks, ∑ i ∈ C, if i ∈ B then w B else 0 :=
      Finset.sum_le_sum one
    _ = ∑ i ∈ C, ∑ B ∈ blocks, if i ∈ B then w B else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ C, d := Finset.sum_le_sum (fun i _ => hload i)
    _ = (C.card : ℝ) * d := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) hd



end Problem
