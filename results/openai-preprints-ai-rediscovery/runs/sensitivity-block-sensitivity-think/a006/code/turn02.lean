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

namespace FractionalFace

open scoped Classical BigOperators

noncomputable def diff {I : Type} (T : Finset I) (z v : I → Bool) : Finset I :=
  T.filter fun i => v i ≠ z i

noncomputable def pin {I : Type} (T : Finset I) (z e : I → Bool) : I → Bool :=
  fun i => if i ∈ T then z i else e i

noncomputable def load {I J : Type} [Fintype J] (w : J → ℝ)
    (y : I → Bool) (E : J → I → Bool) (i : I) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => E j i ≠ y i), w j

noncomputable def failed {I J : Type} [Fintype J] (f : (I → Bool) → Bool)
    (T : Finset I) (z : I → Bool) (E : J → I → Bool) : Finset J :=
  Finset.univ.filter fun j => f (pin T z (E j)) = f z

private theorem bit_not {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

private theorem repair {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (T : Finset I) (z e : I → Bool) (he : f e ≠ f z) :
    ∃ v : I → Bool, f v ≠ f z ∧
      (∀ i, i ∉ diff T z e → v i = e i) ∧
      (f (pin T z e) ≠ f z → diff T z v = ∅) ∧
      diff T z v ⊆ (diff T z e).filter (fun i => f (flip v {i}) ≠ f v) := by
  classical
  let U := Finset.univ.filter fun v : I → Bool =>
    f v ≠ f z ∧ ∀ i, i ∉ diff T z e → v i = e i
  have memU (v : I → Bool) :
      v ∈ U ↔ f v ≠ f z ∧ ∀ i, i ∉ diff T z e → v i = e i := by simp [U]
  obtain ⟨v, hv, hm⟩ := U.exists_min_image (fun u => (diff T z u).card)
    ⟨e, (memU e).mpr ⟨he, fun _ _ => rfl⟩⟩
  obtain ⟨hvf, hvo⟩ := (memU v).mp hv
  refine ⟨v, hvf, hvo, ?_, ?_⟩
  · intro hp
    have hpout (i : I) (hi : i ∉ diff T z e) : pin T z e i = e i := by
      by_cases ht : i ∈ T
      · have hb : e i = z i := by
          by_contra h
          exact hi (Finset.mem_filter.mpr ⟨ht, h⟩)
        simp [pin, ht, hb]
      · simp [pin, ht]
    have hnil : diff T z (pin T z e) = ∅ := by
      ext i
      by_cases hi : i ∈ T <;> simp [diff, pin, hi]
    have h := hm (pin T z e) ((memU _).mpr ⟨hp, hpout⟩)
    change (diff T z v).card ≤ (diff T z (pin T z e)).card at h
    rw [hnil, Finset.card_empty] at h
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  · intro i hi
    obtain ⟨hit, hib⟩ := Finset.mem_filter.mp hi
    have hie : i ∈ diff T z e := by
      by_contra hn
      have hh : e i ≠ z i := by simpa only [hvo i hn] using hib
      exact hn (Finset.mem_filter.mpr ⟨hit, hh⟩)
    refine Finset.mem_filter.mpr ⟨hie, ?_⟩
    intro hsame
    have hout (k : I) (hk : k ∉ diff T z e) : flip v {i} k = e k := by
      have hki : k ≠ i := by
        intro h
        subst k
        exact hk hie
      simpa [flip, hki] using hvo k hk
    have hu := (memU (flip v {i})).mpr ⟨by simpa only [hsame] using hvf, hout⟩
    have hd : diff T z (flip v {i}) = (diff T z v).erase i := by
      ext k
      by_cases hki : k = i
      · subst k
        simp [diff, flip, bit_not hib]
      · simp [diff, flip, hki]
    have hh := hm (flip v {i}) hu
    change (diff T z v).card ≤ (diff T z (flip v {i})).card at hh
    rw [hd, Finset.card_erase_of_mem hi] at hh
    have hpos := Finset.card_pos.mpr ⟨i, hi⟩
    omega

private theorem sum_load {I J : Type} [Fintype J] (w : J → ℝ)
    (T : Finset I) (z : I → Bool) (E : J → I → Bool) :
    (∑ i ∈ T, load w z E i) = ∑ j, w j * ((diff T z (E j)).card : ℝ) := by
  classical
  simp only [load, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ i ∈ T, if E j i ≠ z i then w j else 0) =
        ∑ _i ∈ diff T z (E j), w j := by rw [diff, Finset.sum_filter]
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-- At one compressed fractional packing, every face admits the following cut.
Only rows that fail after pinning the face need repair. At coordinate `i` even
a failed row costs no capacity if its old endpoint already agrees with `z`.
The repair cost of each remaining row is bounded by the opposite sensitivity
on its own subcube, not necessarily the global sensitivity. -/
theorem fractional_face_cut {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x : I → Bool) (initial : J → I → Bool)
    (w : J → ℝ) (cap : I → ℝ) (hw : ∀ j, 0 ≤ w j)
    (he : ∀ j, f (initial j) ≠ f x)
    (hc : ∀ i, load w x initial i ≤ cap i) :
    ∃ (y : I → Bool) (E : J → I → Bool),
      f y = f x ∧ (∀ j, f (E j) ≠ f y) ∧ (∀ i, load w y E i ≤ cap i) ∧
      ∀ (T : Finset I) (z : I → Bool), f z = f y →
        (∀ i, i ∉ T → z i = y i) →
        (∀ i ∈ T,
          (∑ j ∈ (failed f T z E).filter (fun j => E j i ≠ z i), w j) ≤ cap i) →
        ∀ k : J → ℕ,
          (∀ j ∈ failed f T z E, ∀ v : I → Bool, f v ≠ f z →
            (∀ i, i ∉ diff T z (E j) → v i = E j i) →
            ((diff T z (E j)).filter (fun i => f (flip v {i}) ≠ f v)).card ≤ k j) →
          (∑ i ∈ T, load w y E i) ≤ ∑ j ∈ failed f T z E, w j * (k j : ℝ) := by
  classical
  let states := Finset.univ.filter fun p : (I → Bool) × (J → I → Bool) =>
    f p.1 = f x ∧ (∀ j, f (p.2 j) ≠ f p.1) ∧ ∀ i, load w p.1 p.2 i ≤ cap i
  have memSt (p : (I → Bool) × (J → I → Bool)) :
      p ∈ states ↔
        f p.1 = f x ∧ (∀ j, f (p.2 j) ≠ f p.1) ∧ ∀ i, load w p.1 p.2 i ≤ cap i := by
    simp [states]
  obtain ⟨⟨y, E⟩, hs, hmin⟩ := states.exists_min_image
    (fun p => ∑ i, load w p.1 p.2 i) ⟨(x, initial), (memSt _).mpr ⟨rfl, he, hc⟩⟩
  obtain ⟨hy, hE, hcap⟩ := (memSt _).mp hs
  refine ⟨y, E, hy, hE, hcap, ?_⟩
  intro T z hz hzout hfit k hk
  let B := failed f T z E
  have hgood (j : J) (hj : j ∉ B) : f (pin T z (E j)) ≠ f z := by
    simpa [B, failed] using hj
  choose V hV hVo hzero hsen using
    fun j => repair f T z (E j) (by simpa only [hz] using hE j)
  have hout (i : I) (hi : i ∉ T) : load w z V i = load w y E i := by
    have ho (j : J) : V j i = E j i :=
      hVo j i (fun h => hi (Finset.mem_filter.mp h).1)
    simp only [load, ho, hzout i hi]
  have hcapV (i : I) : load w z V i ≤ cap i := by
    by_cases hi : i ∈ T
    · apply le_trans _ (hfit i hi)
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hw j)
      intro j hj
      have hd : i ∈ diff T z (V j) :=
        Finset.mem_filter.mpr ⟨hi, (Finset.mem_filter.mp hj).2⟩
      have hB : j ∈ B := by
        by_contra hn
        simpa [hzero j (hgood j hn)] using hd
      exact Finset.mem_filter.mpr
        ⟨hB, (Finset.mem_filter.mp (Finset.mem_filter.mp (hsen j hd)).1).2⟩
    · exact (hout i hi).le.trans (hcap i)
  have hopt : (∑ i, load w y E i) ≤ ∑ i, load w z V i :=
    hmin (z,V) ((memSt _).mpr ⟨hz.trans hy, hV, hcapV⟩)
  have hrest : (∑ i ∈ Tᶜ, load w z V i) = ∑ i ∈ Tᶜ, load w y E i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hout i (Finset.mem_compl.mp hi)
  calc
    (∑ i ∈ T, load w y E i) ≤ ∑ i ∈ T, load w z V i := by
      linarith only [Finset.sum_add_sum_compl T (load w y E),
        Finset.sum_add_sum_compl T (load w z V), hrest, hopt]
    _ = ∑ j, w j * ((diff T z (V j)).card : ℝ) := sum_load w T z V
    _ = ∑ j ∈ B, w j * ((diff T z (V j)).card : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      simp [hzero j (hgood j hj)]
    _ ≤ ∑ j ∈ failed f T z E, w j * (k j : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hw j)
      exact_mod_cast (Finset.card_le_card (hsen j)).trans (hk j hj (V j) (hV j) (hVo j))

end FractionalFace



end Problem
