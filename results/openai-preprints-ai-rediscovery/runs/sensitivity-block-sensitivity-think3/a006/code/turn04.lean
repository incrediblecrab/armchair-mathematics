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

-- from e05/library/l00
namespace DoubleSlice

def d₀ (f : BitVec 8) : BitVec 8 :=
  f ^^^ (((f &&& 0x55) <<< 1) ||| ((f >>> 1) &&& 0x55))

def d₁ (f : BitVec 8) : BitVec 8 :=
  f ^^^ (((f &&& 0x33) <<< 2) ||| ((f >>> 2) &&& 0x33))

def d₂ (f : BitVec 8) : BitVec 8 :=
  f ^^^ (((f &&& 0x0f) <<< 4) ||| ((f >>> 4) &&& 0x0f))

def fits (f h : BitVec 8) : Prop :=
  let a := d₀ f
  let b := d₁ f
  let c := d₂ f
  let two := (a &&& b) ||| (a &&& c) ||| (b &&& c)
  let e := f ^^^ h
  ((~~~f) &&& (two ||| (e &&& (a ||| b ||| c)))) = 0 ∧
    (f &&& ((a &&& b &&& c) ||| (e &&& two))) = 0

def literal (f : BitVec 8) : Prop :=
  f = 0xaa ∨ f = 0x55 ∨ f = 0xcc ∨ f = 0x33 ∨ f = 0xf0 ∨ f = 0x0f

theorem frozen_or_empty_boundary (f h : BitVec 8)
    (hf : fits f h) (hh : fits h f) :
    f = h ∨ (f = 0 ∧ (h = 0xff ∨ literal h)) ∨
      (h = 0 ∧ (f = 0xff ∨ literal f)) := by
  unfold fits d₀ d₁ d₂ at hf hh
  unfold literal
  bv_decide

theorem fixed_slice_misses_direction (f : BitVec 8) (hf : fits f f) :
    d₀ f = 0 ∨ d₁ f = 0 ∨ d₂ f = 0 := by
  unfold fits d₀ d₁ d₂ at hf
  unfold d₀ d₁ d₂
  bv_decide

theorem three_regions_contra (a b c e A B C : ℝ)
    (ha : 1/4 ≤ a) (hb : 1/4 ≤ b) (hc : 1/4 ≤ c)
    (he : 0 ≤ e) (hvol : a+b+c+e ≤ 1)
    (hA : 2*a*(1-a) ≤ A) (hB : 2*b*(1-b) ≤ B) (hC : 2*c*(1-c) ≤ C)
    (hbd : A+B+C ≤ 4*e) : False := by
  have lower (x : ℝ) (hl : 1/4 ≤ x) (hu : x ≤ 1/2) :
      3/8 ≤ 2*x*(1-x) := by
    have p := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 3/4-x by linarith)
    nlinarith only [p]
  have la := lower a ha (by linarith)
  have lb := lower b hb (by linarith)
  have lc := lower c hc (by linarith)
  linarith only [ha,hb,hc,hvol,hA,hB,hC,hbd,la,lb,lc]

end DoubleSlice

namespace ThreeSingletonCut

open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def up (g : Finset I → Bool) (X : Finset I) : Finset I :=
  (Finset.univ \ X).filter fun i => g (insert i X) ≠ g X

noncomputable def down (g : Finset I → Bool) (X : Finset I) : Finset I :=
  X.filter fun i => g (X.erase i) ≠ g X

private def Budget (g : Finset I → Bool) : Prop :=
  ∀ X, 2 * (up g X).card + 3 * (down g X).card ≤ if g X then 9 else 6

private def loss (g : Finset I → Bool) (S : Finset I) (j : I) : Finset I :=
  S.filter fun a => a ≠ j ∧ g {a,j} = false

private theorem total_loss (g : Finset I → Bool) (S T : Finset I)
    (hs : S.card = 3) (hz : g ∅ = false) (hl : ∀ a ∈ S, g {a} = true)
    (hw : Budget g) : (∑ j ∈ T, (loss g S j).card) ≤ 9 := by
  classical
  have col (a : I) (ha : a ∈ S) :
      (T.filter fun j => a ≠ j ∧ g {a,j} = false).card ≤ 3 := by
    have hsub : (T.filter fun j => a ≠ j ∧ g {a,j} = false) ⊆ up g {a} := by
      intro j hj
      obtain ⟨haj, hd⟩ := (Finset.mem_filter.mp hj).2
      have h' : g {j,a} = false := by rwa [Finset.pair_comm j a]
      simp [up, Ne.symm haj, h', hl a ha]
    have hd : a ∈ down g {a} := by simp [down, hl a ha, hz]
    have hp := Finset.card_pos.mpr ⟨a, hd⟩
    have hb := hw {a}
    simp [hl a ha] at hb
    exact (Finset.card_le_card hsub).trans (by omega)
  calc
    _ = ∑ j ∈ T, ∑ a ∈ S, (if a ≠ j ∧ g {a,j} = false then 1 else 0 : ℕ) := by
      simp [loss]
    _ = ∑ a ∈ S, ∑ j ∈ T, (if a ≠ j ∧ g {a,j} = false then 1 else 0 : ℕ) :=
      Finset.sum_comm
    _ = ∑ a ∈ S, (T.filter fun j => a ≠ j ∧ g {a,j} = false).card := by simp
    _ ≤ ∑ _a ∈ S, 3 := Finset.sum_le_sum col
    _ = 9 := by simp [hs]

set_option maxHeartbeats 2000000 in
private theorem column_dark (g : Finset I → Bool) (S : Finset I)
    (hs : S.card = 3) (hl : ∀ a ∈ S, g {a} = true)
    (hp : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → g {a,b} = true)
    (hw : Budget g) (j : I) (hj : j ∉ S) (hone : (loss g S j).card = 1) :
    g (insert j S) = false := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hone
  have hla : a ∈ loss g S j := by simp [ha]
  obtain ⟨has, haj, hd⟩ := Finset.mem_filter.mp hla
  have ej : ({a,j} : Finset I).erase j = {a} := by
    ext u
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] <;> grind
  have hdj : j ∈ down g {a,j} :=
    Finset.mem_filter.mpr ⟨by simp, by rw [ej, hl a has, hd]; decide⟩
  have hpos := Finset.card_pos.mpr ⟨j, hdj⟩
  have hb₁ := hw {a,j}
  simp [hd] at hb₁
  obtain ⟨b, hbs, hba, hY⟩ :
      ∃ b ∈ S, b ≠ a ∧ g {b,a,j} = false := by
    by_contra hn
    have sub : S.erase a ⊆ up g {a,j} := by
      intro b hb
      obtain ⟨hba, hbs⟩ := Finset.mem_erase.mp hb
      have hbj : b ≠ j := fun e => hj (e ▸ hbs)
      have hg : g {b,a,j} ≠ false := fun h => hn ⟨b, hbs, hba, h⟩
      simp [up, hba, hbj, hd, hg]
    have hh := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem has, hs] at hh
    omega
  have hbj : b ≠ j := fun e => hj (e ▸ hbs)
  have hlb : g {b,j} = true := by
    cases h : g {b,j} with
    | true => rfl
    | false =>
      have hm : b ∈ loss g S j := Finset.mem_filter.mpr ⟨hbs, hbj, h⟩
      rw [ha] at hm
      exact (hba (Finset.mem_singleton.mp hm)).elim
  have e₁ : ({b,a,j} : Finset I).erase j = {b,a} := by
    ext u
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] <;> grind
  have e₂ : ({b,a,j} : Finset I).erase a = {b,j} := by
    ext u
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] <;> grind
  have sub : ({j,a} : Finset I) ⊆ down g {b,a,j} := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_filter.mpr ⟨by simp, by rw [e₁, hp b hbs a has hba, hY]; decide⟩
    · obtain rfl := Finset.mem_singleton.mp hi
      exact Finset.mem_filter.mpr ⟨by simp, by rw [e₂, hlb, hY]; decide⟩
  have h2 := Finset.card_le_card sub
  simp [Ne.symm haj] at h2
  have hb₂ := hw {b,a,j}
  simp [hY] at hb₂
  have hem : up g {b,a,j} = ∅ := Finset.card_eq_zero.mp (by omega)
  have hsub : ({b,a} : Finset I) ⊆ S := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hbs
    · obtain rfl := Finset.mem_singleton.mp hu
      exact has
  have hcard : (S \ {b,a}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hs]
    simp [hba]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
  have hcm : c ∈ S \ {b,a} := by simp [hc]
  obtain ⟨hcs, hcn⟩ := Finset.mem_sdiff.mp hcm
  have hcj : c ≠ j := fun e => hj (e ▸ hcs)
  have hcn' : c ∉ ({b,a,j} : Finset I) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcn ⊢
    tauto
  have hfinal : insert c {b,a,j} = insert j S := by
    ext u
    have hr : u ∈ S \ {b,a} ↔ u = c := by simp [hc]
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
    grind
  cases h : g (insert j S) with
  | false => rfl
  | true =>
    have hm : c ∈ up g {b,a,j} :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcn'⟩, by
        rw [hfinal, h, hY]; decide⟩
    simp [hem] at hm

private theorem active_le (g : Finset I → Bool) (S V : Finset I)
    (hs : S.card = 3) (hz : g ∅ = false) (hl : ∀ a ∈ S, g {a} = true)
    (hw : Budget g) (hv : ∀ j ∈ V, j ∉ S)
    (hp : ∀ j ∈ V, 1 ≤ (loss g S j).card) : V.card ≤ 7 := by
  classical
  by_contra! hn
  have total := total_loss g S V hs hz hl hw
  have low : V.card ≤ ∑ j ∈ V, (loss g S j).card := by
    simpa using Finset.sum_le_sum hp
  have pair (a : I) (ha : a ∈ S) (b : I) (hb : b ∈ S) (hab : a ≠ b) :
      g {a,b} = true := by
    cases he : g {a,b} with
    | true => rfl
    | false =>
      have he' : g {b,a} = false := by rwa [Finset.pair_comm b a]
      have h₁ : b ∈ loss g S a := Finset.mem_filter.mpr ⟨hb, hab.symm, he'⟩
      have h₂ : a ∈ loss g S b := Finset.mem_filter.mpr ⟨ha, hab, he⟩
      have p₁ := Finset.card_pos.mpr ⟨b, h₁⟩
      have p₂ := Finset.card_pos.mpr ⟨a, h₂⟩
      have hna : a ∉ V := fun h => hv a h ha
      have hnb : b ∉ V := fun h => hv b h hb
      have hnt : a ∉ insert b V := by simp [hab, hna]
      have t := total_loss g S (insert a (insert b V)) hs hz hl hw
      rw [Finset.sum_insert hnt, Finset.sum_insert hnb] at t
      omega
  have top : g S = true := by
    cases he : g S with
    | true => rfl
    | false =>
      have incl : S ⊆ down g S := by
        intro a ha
        have hcard : (S.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hs]
        obtain ⟨b, c, hbc, heq⟩ := Finset.card_eq_two.mp hcard
        have heq' : S.erase a = {b,c} := by first | exact heq | exact heq.symm
        have hbs : b ∈ S := Finset.mem_of_mem_erase (by rw [heq']; simp)
        have hcs : c ∈ S := Finset.mem_of_mem_erase (by rw [heq']; simp)
        exact Finset.mem_filter.mpr ⟨ha, by rw [heq', pair b hbs c hcs hbc, he]; decide⟩
      have hh := Finset.card_le_card incl
      have hb := hw S
      simp [he] at hb
      omega
  have mark : (∑ j ∈ V, (if j ∈ up g S then 1 else 0 : ℕ)) ≤ 4 := by
    have hb := hw S
    simp [top] at hb
    calc
      _ = (V ∩ up g S).card := by simp
      _ ≤ (up g S).card := Finset.card_le_card fun _ h => (Finset.mem_inter.mp h).2
      _ ≤ 4 := by omega
  have point (j : I) (hj : j ∈ V) :
      2 ≤ (loss g S j).card + (if j ∈ up g S then 1 else 0 : ℕ) := by
    have h₁ := hp j hj
    by_cases h : (loss g S j).card = 1
    · have hd := column_dark g S hs hl pair hw j (hv j hj) h
      have hm : j ∈ up g S := by simp [up, hv j hj, hd, top]
      simp [h, hm]
    · omega
  have hh := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib] at hh
  simp at hh mark
  omega

private theorem representatives (F : Finset (Finset I))
    (hf : ∀ B ∈ F, B.Nonempty) :
    ∃ K : Finset I, K.card ≤ F.card ∧ ∀ B ∈ F, ∃ i ∈ B, i ∈ K := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert A F hA ih =>
    obtain ⟨K, hK, hh⟩ := ih (fun B hb => hf B (Finset.mem_insert_of_mem hb))
    obtain ⟨i, hi⟩ := hf A (Finset.mem_insert_self _ _)
    refine ⟨insert i K, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hA]
      exact (Finset.card_insert_le _ _).trans (by omega)
    · intro B hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨i, hi, Finset.mem_insert_self _ _⟩
      · obtain ⟨j, hj, hj'⟩ := hh B hb
        exact ⟨j, hj, Finset.mem_insert_of_mem hj'⟩

private theorem four_or_cover (E : Finset (Finset I)) (he : E.card ≤ 4)
    (hn : ∀ B ∈ E, B.Nonempty) :
    (∃ K : Finset I, K.card ≤ 3 ∧ ∀ B ∈ E, ∃ i ∈ B, i ∈ K) ∨
    (E.card = 4 ∧ ∀ A ∈ E, ∀ B ∈ E, A ≠ B → Disjoint A B) := by
  classical
  by_cases h3 : E.card ≤ 3
  · obtain ⟨K, hk, hh⟩ := representatives E hn
    exact Or.inl ⟨K, hk.trans h3, hh⟩
  by_cases shared : ∃ A ∈ E, ∃ B ∈ E, A ≠ B ∧ ∃ i ∈ A, i ∈ B
  · obtain ⟨A, hA, B, hB, hab, i, hiA, hiB⟩ := shared
    let R := (E.erase A).erase B
    have hb' : B ∈ E.erase A := Finset.mem_erase.mpr ⟨hab.symm, hB⟩
    have hr : R.card ≤ 2 := by
      dsimp [R]
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem hA]
      omega
    obtain ⟨K, hk, hh⟩ := representatives R fun C hc =>
      hn C (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
    refine Or.inl ⟨insert i K, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
    intro C hc
    by_cases hca : C = A
    · exact ⟨i, hca ▸ hiA, Finset.mem_insert_self _ _⟩
    by_cases hcb : C = B
    · exact ⟨i, hcb ▸ hiB, Finset.mem_insert_self _ _⟩
    obtain ⟨j, hj, hj'⟩ := hh C
      (Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, hc⟩⟩)
    exact ⟨j, hj, Finset.mem_insert_of_mem hj'⟩
  · refine Or.inr ⟨by omega, fun A ha B hb hab => Finset.disjoint_left.mpr ?_⟩
    intro i hi hj
    exact shared ⟨A, ha, B, hb, hab, i, hi, hj⟩

theorem six_coordinate_cover (g : Finset I → Bool) (S : Finset I)
    (hs : S.card = 3) (hz : g ∅ = false) (hS : ∀ i, i ∈ S ↔ g {i} = true)
    (hw : ∀ X, 2 * (up g X).card + 3 * (down g X).card ≤ if g X then 9 else 6) :
    ∃ T : Finset I, T.card ≤ 6 ∧
      ∀ B : Finset I, B.card ≤ 2 → g B = true → ∃ i ∈ B, i ∈ T := by
  classical
  let E := ((Finset.univ \ S).powersetCard 2).filter fun B => g B = true
  let V := E.biUnion id
  have spec (B : Finset I) : B ∈ E ↔ B ⊆ Finset.univ \ S ∧ B.card = 2 ∧ g B = true := by
    simp [E, and_assoc]
  have vspec (i : I) : i ∈ V ↔ ∃ B ∈ E, i ∈ B := by simp [V]
  have hv (i : I) (hi : i ∈ V) : i ∉ S := by
    obtain ⟨B, hb, hiB⟩ := (vspec i).mp hi
    exact (Finset.mem_sdiff.mp (((spec B).mp hb).1 hiB)).2
  have deg (i : I) (hi : i ∈ V) :
      (E.filter fun B => i ∈ B).card ≤ (loss g S i).card := by
    let U := up g {i}
    have hni := hv i hi
    have hg0 : g {i} = false := by
      cases h : g {i} with
      | false => rfl
      | true => exact (hni ((hS i).mpr h)).elim
    have enc : E.filter (fun B => i ∈ B) ⊆
        (U \ S).image (fun j => insert j {i}) := by
      intro B hB
      obtain ⟨hb, hib⟩ := Finset.mem_filter.mp hB
      obtain ⟨hsub, htwo, htrue⟩ := (spec B).mp hb
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (B.erase i).card = 1 by
        rw [Finset.card_erase_of_mem hib, htwo])
      have hj' : j ∈ B.erase i := by simp [hj]
      obtain ⟨hji, hjB⟩ := Finset.mem_erase.mp hj'
      have hpair : insert j {i} = B := by
        calc
          insert j {i} = insert i {j} := Finset.pair_comm _ _
          _ = B := by rw [← hj, Finset.insert_erase hib]
      refine Finset.mem_image.mpr ⟨j, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hpair⟩
      · simp [U, up, hji, hpair, htrue, hg0]
      · exact (Finset.mem_sdiff.mp (hsub hjB)).2
    have enc_card := (Finset.card_le_card enc).trans Finset.card_image_le
    have cover : S ∪ (U \ S) ⊆ U ∪ loss g S i := by
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · have hai : a ≠ i := fun e => hni (e ▸ ha)
        cases h : g (insert a {i}) with
        | false => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hai, h⟩)
        | true => exact Finset.mem_union_left _ (by simp [U, up, hai, h, hg0])
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp ha).1
    have hd : Disjoint S (U \ S) :=
      Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h
    have hc := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    rw [Finset.card_union_of_disjoint hd] at hc
    have hb := hw {i}
    simp [hg0] at hb
    have hU : U.card ≤ 3 := by dsimp [U]; omega
    omega
  have hl : ∀ a ∈ S, g {a} = true := fun a => (hS a).mp
  have hV := active_le g S V hs hz hl hw hv (by
    intro j hj
    obtain ⟨B, hb, hjB⟩ := (vspec j).mp hj
    exact (Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hb, hjB⟩⟩).trans_le (deg j hj))
  have incid :
      2 * E.card = ∑ i ∈ V, (E.filter fun B => i ∈ B).card := by
    have two (B : Finset I) (hb : B ∈ E) : (V.filter fun i => i ∈ B).card = 2 := by
      have heq : V.filter (fun i => i ∈ B) = B := by
        ext i
        exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨(vspec i).mpr ⟨B,hb,h⟩, h⟩⟩
      rw [heq, ((spec B).mp hb).2.1]
    calc
      _ = ∑ _B ∈ E, 2 := by simp [Nat.mul_comm]
      _ = ∑ B ∈ E, (V.filter fun i => i ∈ B).card :=
        Finset.sum_congr rfl fun B hb => (two B hb).symm
      _ = ∑ B ∈ E, ∑ i ∈ V, (if i ∈ B then 1 else 0 : ℕ) := by
        simp
        apply Finset.sum_congr rfl
        intro B _
        exact congrArg Finset.card (by ext i; simp)
      _ = ∑ i ∈ V, ∑ B ∈ E, (if i ∈ B then 1 else 0 : ℕ) := Finset.sum_comm
      _ = _ := by simp
  have he : E.card ≤ 4 := by
    have ht := (Finset.sum_le_sum deg).trans (total_loss g S V hs hz hl hw)
    omega
  obtain ⟨K, hk, hh⟩ : ∃ K : Finset I, K.card ≤ 3 ∧ ∀ B ∈ E, ∃ i ∈ B, i ∈ K := by
    rcases four_or_cover E he (fun B hb =>
      Finset.card_pos.mp (by rw [((spec B).mp hb).2.1]; decide)) with h | ⟨h4, hd⟩
    · exact h
    · have one (i : I) (hi : i ∈ V) : (E.filter fun B => i ∈ B).card ≤ 1 := by
        obtain ⟨B, hb, hiB⟩ := (vspec i).mp hi
        have sub : E.filter (fun A => i ∈ A) ⊆ {B} := by
          intro A hA
          obtain ⟨ha, hiA⟩ := Finset.mem_filter.mp hA
          apply Finset.mem_singleton.mpr
          by_contra hn
          exact (Finset.disjoint_left.mp (hd A ha B hb hn)) hiA hiB
        simpa using Finset.card_le_card sub
      have hcount := Finset.sum_le_sum one
      simp at hcount
      omega
  refine ⟨S ∪ K, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  intro B hsize htrue
  by_cases hit : ∃ i ∈ B, i ∈ S
  · obtain ⟨i, hi, hi'⟩ := hit
    exact ⟨i, hi, Finset.mem_union_left _ hi'⟩
  have hsub : B ⊆ Finset.univ \ S := fun i hi =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hit ⟨i, hi, h⟩⟩
  have htwo : B.card = 2 := by
    by_contra hn
    rcases (show B.card = 0 ∨ B.card = 1 by omega) with h0 | h1
    · have hb := Finset.card_eq_zero.mp h0
      rw [hb, hz] at htrue
      contradiction
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      exact hit ⟨i, by simp, (hS i).mpr htrue⟩
  obtain ⟨i, hi, hi'⟩ := hh B ((spec B).mpr ⟨hsub, htwo, htrue⟩)
  exact ⟨i, hi, Finset.mem_union_right _ hi'⟩

-- At a first accepting-to-rejecting addition, every accepting predecessor
-- propagates to a distinct sensitive deletion at the rejecting endpoint.
private theorem short_free_step (g : Finset I → Bool) (D : Finset I)
    (hw : Budget g) (short : ∀ X ⊆ D, X.card ≤ 2 → g X = false) :
    ∀ X ⊆ D, g X = true → ∀ i ∈ D, g (insert i X) = true := by
  classical
  suffices H : ∀ n : ℕ, ∀ X : Finset I, X.card = n → X ⊆ D → g X = true →
      ∀ i ∈ D, g (insert i X) = true by
    exact fun X hX hg i hi => H X.card X rfl hX hg i hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hn hX hg i hi
    cases hc : g (insert i X) with
    | true => rfl
    | false =>
      exfalso
      let Y := insert i X
      have hy : g Y = false := hc
      have hin : i ∉ X := by
        intro hx
        simp [Finset.insert_eq_of_mem hx, hg] at hc
      have hup : i ∈ up g X := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hin⟩, by rw [hc, hg]; decide⟩
      have hpos := Finset.card_pos.mpr ⟨i, hup⟩
      have hb := hw X
      simp [hg] at hb
      let F := X \ down g X
      have hds : down g X ⊆ X := fun _ h => (Finset.mem_filter.mp h).1
      have hF : F.card = X.card - (down g X).card := Finset.card_sdiff_of_subset hds
      have live (j : I) (hj : j ∈ F) : g (X.erase j) = true := by
        obtain ⟨hjX, hnot⟩ := Finset.mem_sdiff.mp hj
        cases e : g (X.erase j) with
        | true => rfl
        | false =>
          exact (hnot (Finset.mem_filter.mpr ⟨hjX, by rw [e, hg]; decide⟩)).elim
      have hsize : ¬ X.card ≤ 2 := by
        intro h
        have z := short X hX h
        simp [hg] at z
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
      have hax := (Finset.mem_sdiff.mp ha).1
      have hx4 : 4 ≤ X.card := by
        by_contra! hl
        have small : (X.erase a).card ≤ 2 := by
          rw [Finset.card_erase_of_mem hax]
          omega
        have z := short (X.erase a) (fun _ hk => hX (Finset.mem_of_mem_erase hk)) small
        simp [live a ha] at z
      have sub : insert i F ⊆ down g Y := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · have er : Y.erase j = X := by
            ext k
            simp only [Y, Finset.mem_erase, Finset.mem_insert] <;> grind
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, by
            rw [er, hg, hy]; decide⟩
        · have hjX := (Finset.mem_sdiff.mp hj).1
          have hji : j ≠ i := fun e => hin (e ▸ hjX)
          have hlt : (X.erase j).card < n := by
            rw [Finset.card_erase_of_mem hjX, ← hn]
            omega
          have lit := ih (X.erase j).card hlt (X.erase j) rfl
            (fun _ hk => hX (Finset.mem_of_mem_erase hk)) (live j hj) i hi
          have er : Y.erase j = insert i (X.erase j) := by
            ext k
            simp only [Y, Finset.mem_erase, Finset.mem_insert] <;> grind
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hjX, by
            rw [er, lit, hy]; decide⟩
      have hni : i ∉ F := fun h => hin (Finset.mem_sdiff.mp h).1
      have hh := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem hni] at hh
      have hby := hw Y
      simp [hy] at hby
      omega

/-- At weighted budget `(3,3/2)`, if exactly three singletons accept at a
rejecting empty input, it has a zero-certificate of size at most nine.
This bounds fractional as well as integral packing mass at that input. -/
theorem nine_coordinate_certificate (g : Finset I → Bool) (S : Finset I)
    (hs : S.card = 3) (hz : g ∅ = false) (hS : ∀ i, i ∈ S ↔ g {i} = true)
    (hw : ∀ X, 2 * (up g X).card + 3 * (down g X).card ≤ if g X then 9 else 6) :
    ∃ K : Finset I, K.card ≤ 9 ∧ ∀ B : Finset I, g B = true → ∃ i ∈ B, i ∈ K := by
  classical
  obtain ⟨T, ht, hit⟩ := six_coordinate_cover g S hs hz hS hw
  let D := Finset.univ \ T
  have short (B : Finset I) (hBD : B ⊆ D) (hsz : B.card ≤ 2) : g B = false := by
    cases h : g B with
    | false => rfl
    | true =>
      obtain ⟨j, hj, hjT⟩ := hit B hsz h
      exact ((Finset.mem_sdiff.mp (hBD hj)).2 hjT).elim
  have step := short_free_step g D hw short
  let F := D.powerset.filter fun X => g X = false
  have hne : F.Nonempty := ⟨∅, by simp [F, hz]⟩
  obtain ⟨X, hXF, hmax⟩ := Finset.exists_max_image F Finset.card hne
  have hxD : X ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hXF).1
  have hx : g X = false := (Finset.mem_filter.mp hXF).2
  have guards : D \ X ⊆ up g X := by
    intro i hi
    obtain ⟨hiD, hnot⟩ := Finset.mem_sdiff.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, ?_⟩
    rw [hx]
    intro he
    have hs' : insert i X ⊆ D := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hiD
      · exact hxD hj
    have hf : insert i X ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs', he⟩
    have hm := hmax (insert i X) hf
    rw [Finset.card_insert_of_notMem hnot] at hm
    omega
  have hb := hw X
  simp [hx] at hb
  have hh := Finset.card_le_card guards
  have hguardc : (D \ X).card ≤ 3 := by omega
  refine ⟨T ∪ (D \ X), (Finset.card_union_le _ _).trans (by omega), ?_⟩
  intro B hB
  by_contra nohit
  have inside : B ⊆ X := by
    intro j hj
    have htj : j ∉ T := fun h => nohit ⟨j, hj, Finset.mem_union_left _ h⟩
    have hjD : j ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htj⟩
    by_contra hnx
    exact nohit ⟨j, hj, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hjD, hnx⟩)⟩
  have extend (A : Finset I) (hA : A ⊆ D) : g (B ∪ A) = true := by
    induction A using Finset.induction_on with
    | empty => simpa using hB
    | @insert i A _ ih =>
      have hiD : i ∈ D := hA (Finset.mem_insert_self _ _)
      have hAD : A ⊆ D := fun _ hj => hA (Finset.mem_insert_of_mem hj)
      have hsub : B ∪ A ⊆ D := by
        intro j hj
        rcases Finset.mem_union.mp hj with hj | hj
        · exact hxD (inside hj)
        · exact hAD hj
      have eqn : B ∪ insert i A = insert i (B ∪ A) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_union] <;> tauto
      rw [eqn]
      exact step (B ∪ A) hsub (ih hAD) i hiD
  have eu : B ∪ X = X := by
    ext j
    exact Finset.mem_union.trans ⟨fun h => h.elim (fun hj => inside hj) id, Or.inr⟩
  have lit := extend X hxD
  rw [eu, hx] at lit
  contradiction

end ThreeSingletonCut



end Problem
