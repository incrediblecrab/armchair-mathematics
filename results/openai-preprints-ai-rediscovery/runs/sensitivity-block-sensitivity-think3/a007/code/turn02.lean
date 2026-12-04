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

namespace GridResolution

noncomputable def exits {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

private def Code {C : Type} (z : C × Bool → Bool) : Prop :=
  ∃ c : C, ∀ e : C × Bool, z e = decide (e.1 = c)

private noncomputable def readGrid {R C : Type}
    (z : R × (C × Bool) → Bool) : Bool :=
  decide (∃ r : R, Code (fun e => z (r, e)))

private theorem read_true {R C : Type} (z : R × (C × Bool) → Bool) :
    readGrid z = true ↔ ∃ r : R, Code (fun e => z (r, e)) := by
  simp [readGrid]

private theorem read_zero (R C : Type) :
    readGrid (fun _ : R × (C × Bool) => false) = false := by
  classical
  have h : ¬ ∃ _r : R, Code (fun _ : C × Bool => false) := by
    rintro ⟨_, c, hc⟩
    simpa using hc (c, false)
  simp [readGrid, h]

private theorem unique_repair {C : Type} (z : C × Bool → Bool)
    {p q : C × Bool}
    (hp : Code (fun e => if e = p then !(z e) else z e))
    (hq : Code (fun e => if e = q then !(z e) else z e)) : p = q := by
  classical
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := hq
  have hb : (!p.2) ≠ p.2 := by cases p.2 <;> decide
  have agree (j : C) (hj : j ≠ q.1) : decide (j = c) = decide (j = d) := by
    let e : C × Bool := (j, !p.2)
    have ep : e ≠ p := fun h => hb (congrArg Prod.snd h)
    have eq' : e ≠ q := fun h => hj (congrArg Prod.fst h)
    have h₁ : z e = decide (j = c) := by
      simpa only [if_neg ep] using hc e
    have h₂ : z e = decide (j = d) := by
      simpa only [if_neg eq'] using hd e
    exact h₁.symm.trans h₂
  have hcd : c = d := by
    by_contra h
    by_cases hj : c = q.1
    · have hdq : d ≠ q.1 := fun e => h (hj.trans e.symm)
      simpa [Ne.symm h] using agree d hdq
    · simpa [h] using agree c hj
  subst d
  by_contra hpq
  have h₁ : !(z p) = decide (p.1 = c) := by simpa using hc p
  have h₂ : z p = decide (p.1 = c) := by simpa [hpq] using hd p
  have hh := h₁.trans h₂.symm
  cases h : z p <;> simp [h] at hh

private theorem grid_cost {R C : Type} [Fintype R] [Fintype C]
    (x : R × (C × Bool) → Bool) :
    (exits readGrid x).card ≤
      (if readGrid x then 2 * Fintype.card C else Fintype.card R) := by
  classical
  let T := exits readGrid x
  have keep (k : R × (C × Bool)) (r : R) (hr : r ≠ k.1) :
      (fun e => flip x {k} (r, e)) = (fun e => x (r, e)) := by
    funext e
    have h : (r,e) ≠ k := fun he => hr (congrArg Prod.fst he)
    simp [flip, h]
  have cross (k : T) : readGrid (flip x {k.val}) ≠ readGrid x :=
    (Finset.mem_filter.mp k.property).2
  change T.card ≤ _
  cases hx : readGrid x with
  | false =>
    have repair (k : T) :
        Code (fun e => if e = k.val.2 then !(x (k.val.1,e)) else x (k.val.1,e)) := by
      have hy : readGrid (flip x {k.val}) = true := by simpa [hx] using cross k
      obtain ⟨r, hr⟩ := (read_true _).mp hy
      have he : r = k.val.1 := by
        by_contra h
        rw [keep k.val r h] at hr
        have h' : readGrid x = true := (read_true _).mpr ⟨r, hr⟩
        simp [hx] at h'
      subst r
      rcases k with ⟨⟨r,p⟩,hk⟩
      simpa [flip] using hr
    have inj : Function.Injective (fun k : T => k.val.1) := by
      intro a b hab
      change a.val.1 = b.val.1 at hab
      apply Subtype.ext
      apply Prod.ext hab
      have hb := repair b
      rw [← hab] at hb
      exact unique_repair _ (repair a) hb
    simpa using Fintype.card_le_of_injective _ inj
  | true =>
    obtain ⟨r, hr⟩ := (read_true _).mp hx
    have row (k : T) : k.val.1 = r := by
      by_contra h
      have h' : Code (fun e => flip x {k.val} (r,e)) := by
        rw [keep k.val r (Ne.symm h)]
        exact hr
      have hy : readGrid (flip x {k.val}) = true := (read_true _).mpr ⟨r,h'⟩
      exact cross k (hy.trans hx.symm)
    have inj : Function.Injective (fun k : T => k.val.2) := by
      intro a b hab
      exact Subtype.ext (Prod.ext ((row a).trans (row b).symm) hab)
    simpa [Fintype.card_prod, Nat.mul_comm] using Fintype.card_le_of_injective _ inj

/-- A coordinate with `u` rows and `v` columns can host `u*v` block
occurrences. Its sensitivity cost is `u` at a decoded zero and `2*v`
at a decoded one. -/
theorem resolve_directed {I A : Type} [Fintype I] [Fintype A]
    (f : (I → Bool) → Bool) (B : A → Finset I)
    (hit : ∀ a, f (flip (fun _ => false) (B a)) ≠ f (fun _ => false))
    (u v : I → ℕ)
    (slot : ∀ i, {a : A // i ∈ B a} ↪ (Fin (u i) × Fin (v i)))
    (s : ℕ)
    (budget : ∀ x, (∑ i ∈ exits f x, (if x i then 2 * v i else u i)) ≤ s) :
    ∃ g : ((Σ i, Fin (u i) × (Fin (v i) × Bool)) → Bool) → Bool,
      sensitivity g ≤ s ∧ Fintype.card A ≤ blockSensitivityAt g (fun _ => false) := by
  classical
  let J := fun i => Fin (u i) × (Fin (v i) × Bool)
  let row (z : Sigma J → Bool) (i : I) := fun p : J i => z ⟨i,p⟩
  let decode (z : Sigma J → Bool) := fun i => readGrid (row z i)
  let g := fun z => f (decode z)
  refine ⟨g, ?_, ?_⟩
  · apply Finset.sup_le
    intro z _
    let T := exits f (decode z)
    let U := fun i => exits readGrid (row z i)
    have sub : exits g z ⊆ T.sigma U := by
      rintro ⟨i,p⟩ hk
      let k : Sigma J := ⟨i,p⟩
      have cross : f (decode (flip z {k})) ≠ f (decode z) :=
        (Finset.mem_filter.mp hk).2
      have at_i : decode (flip z {k}) i = readGrid (flip (row z i) {p}) := by
        apply congrArg readGrid
        funext q
        simp [row, flip, k]
      have away (j : I) (hj : j ≠ i) : decode (flip z {k}) j = decode z j := by
        apply congrArg readGrid
        funext q
        have h : (⟨j,q⟩ : Sigma J) ≠ k := fun e => hj (congrArg Sigma.fst e)
        simp [row, flip, h]
      have ch : readGrid (flip (row z i) {p}) ≠ decode z i := by
        intro he
        apply cross
        apply congrArg f
        funext j
        by_cases hj : j = i
        · subst j; exact at_i.trans he
        · exact away j hj
      have opp : readGrid (flip (row z i) {p}) = !(decode z i) := by
        cases h₁ : readGrid (flip (row z i) {p}) <;> cases h₂ : decode z i <;>
          simp_all
      have move : decode (flip z {k}) = flip (decode z) {i} := by
        funext j
        by_cases hj : j = i
        · subst j; simpa [flip] using at_i.trans opp
        · simpa [flip, hj] using away j hj
      rw [move] at cross
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, cross⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, ch⟩⟩
    change (exits g z).card ≤ s
    calc
      _ ≤ (T.sigma U).card := Finset.card_le_card sub
      _ = ∑ i ∈ T, (U i).card := Finset.card_sigma _ _
      _ ≤ ∑ i ∈ T, (if decode z i then 2 * v i else u i) := by
        apply Finset.sum_le_sum
        intro i _
        simpa [U, decode] using grid_cost (row z i)
      _ ≤ s := budget _
  · let loc (i : I) (a : A) : Option (Fin (u i) × Fin (v i)) :=
      if h : i ∈ B a then some (slot i ⟨a,h⟩) else none
    let W (a : A) : Finset (Sigma J) :=
      Finset.univ.filter fun k => loc k.1 a = some (k.2.1,k.2.2.1)
    let zero := fun _ : Sigma J => false
    have base : decode zero = fun _ => false := by
      funext i
      exact read_zero _ _
    have mark (a : A) (i : I) (p : J i) :
        row (flip zero (W a)) i p = decide (loc i a = some (p.1,p.2.1)) := by
      by_cases h : loc i a = some (p.1,p.2.1) <;> simp [row, flip, W, zero, h]
    have active (a : A) : decode (flip zero (W a)) = flip (fun _ => false) (B a) := by
      funext i
      by_cases h : i ∈ B a
      · have hy : readGrid (row (flip zero (W a)) i) = true := by
          apply (read_true _).mpr
          refine ⟨(slot i ⟨a,h⟩).1, (slot i ⟨a,h⟩).2, ?_⟩
          intro e
          rw [mark]
          simp [loc, h, Prod.ext_iff, eq_comm]
        simpa [decode, flip, h] using hy
      · have hrow : row (flip zero (W a)) i = fun _ => false := by
          funext p
          simp [mark, loc, h]
        change readGrid _ = _
        rw [hrow, read_zero]
        simp [flip,h]
    have hits (a : A) : g (flip zero (W a)) ≠ g zero := by
      change f (decode _) ≠ f (decode _)
      rw [active, base]
      exact hit a
    have ne (a : A) : (W a).Nonempty := by
      by_contra hh
      have he := Finset.not_nonempty_iff_eq_empty.mp hh
      apply hits a
      apply congrArg g
      funext k
      simp [he, flip]
    have sep {a b : A} (h : a ≠ b) : Disjoint (W a) (W b) := by
      apply Finset.disjoint_left.mpr
      intro k ha hb
      have pa := (Finset.mem_filter.mp ha).2
      have pb := (Finset.mem_filter.mp hb).2
      by_cases h₁ : k.1 ∈ B a <;> by_cases h₂ : k.1 ∈ B b
      · have e : slot k.1 ⟨a,h₁⟩ = slot k.1 ⟨b,h₂⟩ := by
          simpa [loc,h₁,h₂] using pa.trans pb.symm
        exact h (congrArg Subtype.val ((slot k.1).injective e))
      · simp [loc,h₂] at pb
      · simp [loc,h₁] at pa
      · simp [loc,h₁] at pa
    have inj : Function.Injective W := by
      intro a b he
      by_contra h
      obtain ⟨k,hk⟩ := ne a
      exact Finset.disjoint_left.mp (sep h) hk (he ▸ hk)
    let family := Finset.univ.image W
    have ok : (∀ X ∈ family, ∀ Y ∈ family, X ≠ Y → Disjoint X Y) ∧
        (∀ X ∈ family, X.Nonempty ∧ g (flip zero X) ≠ g zero) := by
      constructor
      · intro X hX Y hY h
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hX
        obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hY
        exact sep (fun e => h (congrArg W e))
      · intro X hX
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hX
        exact ⟨ne a, hits a⟩
    change Fintype.card A ≤ blockSensitivityAt g zero
    unfold blockSensitivityAt
    apply le_trans _ (Finset.le_sup (Finset.mem_univ family))
    rw [if_pos ok]
    simp [family, Finset.card_image_of_injective _ inj]

theorem resolve_overlaps {I A : Type} [Fintype I] [Fintype A]
    (f : (I → Bool) → Bool) (B : A → Finset I)
    (hit : ∀ a, f (flip (fun _ => false) (B a)) ≠ f (fun _ => false))
    (u v : I → ℕ)
    (slot : ∀ i, {a : A // i ∈ B a} ↪ (Fin (u i) × Fin (v i)))
    (s : ℕ)
    (budget : ∀ x, (∑ i ∈ exits f x, max (u i) (2 * v i)) ≤ s) :
    ∃ g : ((Σ i, Fin (u i) × (Fin (v i) × Bool)) → Bool) → Bool,
      sensitivity g ≤ s ∧ Fintype.card A ≤ blockSensitivityAt g (fun _ => false) := by
  apply resolve_directed f B hit u v slot s
  intro x
  refine le_trans (Finset.sum_le_sum ?_) (budget x)
  intro i _
  split
  · exact le_max_right _ _
  · exact le_max_left _ _

end GridResolution



end Problem
