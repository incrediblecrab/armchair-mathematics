```lean
namespace SepticPlateau

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem positiveMean {α : Type*} [Fintype α] [Nonempty α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (x₀ : α) (hx₀ : 0 < w x₀) :
    0 < average w := by
  unfold average
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.sum_pos' (fun x _ => hw x) ⟨x₀, Finset.mem_univ _, hx₀⟩)

private theorem lossTest (old new a w v : ℝ) (hw : 0 < w)
    (e : new = old - 4 * a * w * v) (hn : old ≤ new) : ¬ 0 < a * v := by
  intro h
  have hp := mul_pos (mul_pos (show (0 : ℝ) < 4 by norm_num) hw) h
  nlinarith only [hp, e, hn]

section

variable {n : ℕ}
local notation "I" => Fin n

def bot (q : Finset I) : Cube I := fun i => decide (i ∉ q)
def top (q : Finset I) : Cube I := fun i => decide (i ∈ q)
def opp (x : Cube I) : Cube I := fun i => !(x i)

def Corners (f : Cube I → ℝ) : Prop :=
  ∀ q : Finset I, q.card ≤ 3 → f (bot q) = -1 ∧ f (top q) = 1

def Pins (p m : Finset I) (x : Cube I) : Prop :=
  (∀ i ∈ p, x i = false) ∧ (∀ i ∈ m, x i = true)

def Label (f : Cube I → ℝ) (p m t : Finset I) (a : ℝ) : Prop :=
  ∀ x, Pins p m x → f x = a * character t x

noncomputable def wt (p m : Finset I) (x : Cube I) : ℝ := by
  classical
  exact if Pins p m x then 1 else 0

noncomputable def term (p m t : Finset I) (x : Cube I) : ℝ :=
  wt p m x * character t x

noncomputable def step (f : Cube I → ℝ) (p m t : Finset I) (a : ℝ)
    (x : Cube I) : ℝ :=
  f x - (2 * a) * (term p m t x - term p m t (opp x))

private theorem fitsBot {p m q : Finset I} (hs : p ⊆ q) (hd : Disjoint q m) :
    Pins p m (bot q) := by
  constructor
  · intro i hi
    simp [bot, hs hi]
  · intro i hi
    have hn : i ∉ q := fun h => Finset.disjoint_left.mp hd h hi
    simp [bot, hn]

private theorem fitsTop {p m q : Finset I} (hs : m ⊆ q) (hd : Disjoint p q) :
    Pins p m (top q) := by
  constructor
  · intro i hi
    simp [top, Finset.disjoint_left.mp hd hi]
  · intro i hi
    simp [top, hs hi]

private theorem charBot {t p : Finset I} (hd : Disjoint t p) :
    character t (bot p) = (-1 : ℝ)^t.card := calc
  _ = ∏ _i ∈ t, (-1 : ℝ) := Finset.prod_congr rfl fun i hi => by
    simp [bot, sign, Finset.disjoint_left.mp hd hi]
  _ = _ := by simp

private theorem charTop {t m : Finset I} (hd : Disjoint t m) :
    character t (top m) = 1 :=
  Finset.prod_eq_one fun i hi => by simp [top, sign, Finset.disjoint_left.mp hd hi]

private theorem toggleBot (i : I) (p : Finset I) (hi : i ∉ p) :
    cutToggle i (bot p) = bot (insert i p) := by
  funext j
  by_cases h : i = j
  · subst j; simp [cutToggle, bot, hi]
  · simp [cutToggle, bot, h, Ne.symm h]

private theorem toggleTop (i : I) (m : Finset I) (hi : i ∉ m) :
    cutToggle i (top m) = top (insert i m) := by
  funext j
  by_cases h : i = j
  · subst j; simp [cutToggle, top, hi]
  · simp [cutToggle, top, h, Ne.symm h]

theorem parityMargins {f : Cube I → ℝ} (hc : Corners f)
    {p m t : Finset I} {a : ℝ} (hd : Disjoint p m)
    (htp : Disjoint t p) (htm : Disjoint t m)
    (hl : Label f p m t a) (ht : t.Nonempty) :
    3 ≤ p.card ∧ 3 ≤ m.card := by
  obtain ⟨i, hi⟩ := ht
  have hip := Finset.disjoint_left.mp htp hi
  have him := Finset.disjoint_left.mp htm hi
  constructor
  · by_contra! h
    have hs : (insert i p).card ≤ 3 := by rw [Finset.card_insert_of_notMem hip]; omega
    have hd' : Disjoint (insert i p) m := by simp [him, hd]
    have e₀ := hl _ (fitsBot (Finset.Subset.rfl : p ⊆ p) hd)
    have e₁ := hl _ (fitsBot (Finset.subset_insert i p) hd')
    rw [(hc p (by omega)).1] at e₀
    rw [(hc _ hs).1, ← toggleBot i p hip, cut_toggle_char, if_pos hi] at e₁
    linarith only [e₀, e₁]
  · by_contra! h
    have hs : (insert i m).card ≤ 3 := by rw [Finset.card_insert_of_notMem him]; omega
    have hd' : Disjoint p (insert i m) := by simp [hip, hd]
    have e₀ := hl _ (fitsTop (Finset.Subset.rfl : m ⊆ m) hd)
    have e₁ := hl _ (fitsTop (Finset.subset_insert i m) hd')
    rw [(hc m (by omega)).2] at e₀
    rw [(hc _ hs).2, ← toggleTop i m him, cut_toggle_char, if_pos hi] at e₁
    linarith only [e₀, e₁]

theorem classifyLabel {f : Cube I → ℝ} (hc : Corners f)
    {p m t : Finset I} {a : ℝ} (hd : Disjoint p m)
    (htp : Disjoint t p) (htm : Disjoint t m)
    (hl : Label f p m t a) (hk : p.card + m.card + t.card ≤ 8) :
    t = ∅ ∨ (t.card = 1 ∧ a = 1) := by
  by_cases he : t = ∅
  · exact Or.inl he
  right
  have hne := Finset.nonempty_iff_ne_empty.mpr he
  have ht := Finset.card_pos.mpr hne
  obtain ⟨hp, hm⟩ := parityMargins hc hd htp htm hl hne
  have eb := hl _ (fitsBot (Finset.Subset.rfl : p ⊆ p) hd)
  have et := hl _ (fitsTop (Finset.Subset.rfl : m ⊆ m) hd)
  rw [charBot htp] at eb
  rw [charTop htm, mul_one] at et
  have h₁ : t.card = 1 := by
    by_contra h
    have h₂ : t.card = 2 := by omega
    rw [(hc p (by omega)).1, h₂] at eb
    rw [(hc m (by omega)).2] at et
    norm_num at eb
    linarith only [eb, et]
  refine ⟨h₁, ?_⟩
  by_cases h : p.card ≤ 3
  · rw [(hc p h).1, h₁, pow_one] at eb
    linarith only [eb]
  · exact et.symm.trans (hc m (by omega)).2

private theorem wt_toggle {p m : Finset I} {j : I} (hp : j ∉ p) (hm : j ∉ m)
    (x : Cube I) : wt p m (cutToggle j x) = wt p m x := by
  classical
  have fix (s : Finset I) (hs : j ∉ s) (i : I) (hi : i ∈ s) :
      cutToggle j x i = x i := by
    have h : j ≠ i := by rintro rfl; exact hs hi
    simp [cutToggle,h]
  have h : Pins p m (cutToggle j x) ↔ Pins p m x := by
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨fun i hi => (fix p hp i hi).symm.trans (h₁ i hi),
        fun i hi => (fix m hm i hi).symm.trans (h₂ i hi)⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨fun i hi => (fix p hp i hi).trans (h₁ i hi),
        fun i hi => (fix m hm i hi).trans (h₂ i hi)⟩
  simp only [wt, h]

private theorem vanish {p m t : Finset I} {i j : I} (hp : j ∉ p) (hm : j ∉ m)
    (h : (j ∈ t ∧ j ≠ i) ∨ (j ∉ t ∧ j = i)) :
    fourierCoeff (term p m t) {i} = 0 := by
  let G (x : Cube I) := term p m t x * character {i} x
  have hg (x : Cube I) : G (cutToggle j x) = -G x := by
    dsimp only [G, term]
    rw [wt_toggle hp hm, cut_toggle_char, cut_toggle_char]
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,rfl⟩
    · simp [h₁,h₂]
    · simp [h₁]
  have e := (cutToggle j).sum_comp G
  simp_rw [hg, Finset.sum_neg_distrib] at e
  have hz : ∑ x, G x = 0 := by linarith only [e]
  rw [coeffAvg (inferInstance : Fintype (Cube I))]
  change _ * (∑ x, G x) = 0
  rw [hz, mul_zero]

private theorem fixed {p m : Finset I} (i : I) (b : Bool)
    (hf : ∀ x, Pins p m x → x i = b) :
    fourierCoeff (term p m ∅) {i} = average (wt p m) * sign b := by
  classical
  have he (x : Cube I) :
      term p m ∅ x * character {i} x = sign b * wt p m x := by
    by_cases h : Pins p m x
    · simp [term, character, wt, h, hf x h]
    · simp [term, wt, h]
  rw [coeffAvg (inferInstance : Fintype (Cube I))]
  simp_rw [he]
  rw [cut_avg_scale, mul_comm]

theorem term_coeff (p m t : Finset I) (hd : Disjoint p m)
    (htp : Disjoint t p) (htm : Disjoint t m) (i : I) :
    fourierCoeff (term p m t) {i} = average (wt p m) *
      (if t = ∅ then
        ((if i ∈ p then 1 else 0) - (if i ∈ m then 1 else 0))
       else if t = {i} then 1 else 0) := by
  classical
  by_cases he : t = ∅
  · subst t
    by_cases hp : i ∈ p
    · have hm := Finset.disjoint_left.mp hd hp
      simpa [hp, hm, sign] using fixed i false (fun x h => h.1 i hp)
    by_cases hm : i ∈ m
    · simpa [hp, hm, sign] using fixed i true (fun x h => h.2 i hm)
    simpa [hp,hm] using
      (vanish (t := (∅ : Finset I)) (i := i) hp hm (Or.inr ⟨by simp,rfl⟩))
  · rw [if_neg he]
    by_cases hi : t = {i}
    · subst t
      rw [if_pos rfl, mul_one, coeffAvg (inferInstance : Fintype (Cube I))]
      simp only [term, mul_assoc, cut_char_self, mul_one]
    rw [if_neg hi, mul_zero]
    obtain ⟨j,hj,hji⟩ : ∃ j ∈ t, j ≠ i := by
      by_contra! h
      apply hi
      obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.mpr he
      ext k
      constructor
      · intro hk
        exact Finset.mem_singleton.mpr (h k hk)
      · intro hk
        rw [Finset.mem_singleton.mp hk, ← h b hb]
        exact hb
    exact vanish (Finset.disjoint_left.mp htp hj) (Finset.disjoint_left.mp htm hj)
      (Or.inl ⟨hj,hji⟩)

def direction (p m t : Finset I) : ℝ :=
  if t = ∅ then (p.card : ℝ) - m.card else if t.card = 1 then 1 else 0

theorem term_score (p m t : Finset I) (hd : Disjoint p m)
    (htp : Disjoint t p) (htm : Disjoint t m) :
    singletonSum (term p m t) = average (wt p m) * direction p m t := by
  classical
  unfold singletonSum
  simp_rw [term_coeff p m t hd htp htm]
  rw [← Finset.mul_sum]
  congr 1
  by_cases he : t = ∅
  · subst t
    have cardSum (s : Finset I) :
        (∑ i : I, (if i ∈ s then (1 : ℝ) else 0)) = s.card := by
      rw [← Finset.sum_filter]
      simp
    simp [direction, Finset.sum_sub_distrib, cardSum]
  · by_cases h : t.card = 1
    · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp h
      simp [direction]
    · have hn (i : I) : t ≠ {i} := by rintro rfl; simp at h
      simp [direction, he,h,hn]

private theorem sub_score (f g : Cube I → ℝ) :
    singletonSum (fun x => f x - g x) = singletonSum f - singletonSum g := by
  unfold singletonSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coeffAvg (inferInstance : Fintype (Cube I)), average, sub_mul,
    Finset.sum_sub_distrib, mul_sub]

private theorem scale_score (a : ℝ) (f : Cube I → ℝ) :
    singletonSum (fun x => a * f x) = a * singletonSum f := by
  simp only [singletonSum, pack_coeff_scale, Finset.mul_sum]

private theorem opp_score (u : Cube I → ℝ) :
    singletonSum (fun x => u (opp x)) = -singletonSum u := by
  have e : (fun x => u (opp x)) =
      (fun x => u (delayReflect (fun _ : I => true) x)) := rfl
  rw [e]
  unfold singletonSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(delay_reflect_laws u (fun _ => true)).2]
  simp [character, sign]

theorem step_score (f : Cube I → ℝ) (p m t : Finset I) (a : ℝ)
    (hd : Disjoint p m) (htp : Disjoint t p) (htm : Disjoint t m) :
    singletonSum (step f p m t a) =
      singletonSum f - 4 * a * average (wt p m) * direction p m t := by
  unfold step
  rw [sub_score, scale_score, sub_score, opp_score, term_score p m t hd htp htm]
  ring

private theorem wt_pos (p m : Finset I) (hd : Disjoint p m) :
    0 < average (wt p m) := by
  refine positiveMean (wt p m) ?_ (bot p) ?_
  · intro x
    unfold wt
    split <;> norm_num
  · simp [wt, fitsBot (Finset.Subset.rfl : p ⊆ p) hd]

private theorem preserves {f : Cube I → ℝ} {p m t : Finset I} {a : ℝ}
    (hc : Corners f) (hp : 4 ≤ p.card) (hm : 4 ≤ m.card) :
    Corners (step f p m t a) := by
  intro q hq
  have hb : ¬Pins p m (bot q) := by
    intro h
    have sub : p ⊆ q := by
      intro i hi
      by_contra hn
      simpa [bot,hn] using h.1 i hi
    have := Finset.card_le_card sub
    omega
  have ht : ¬Pins p m (top q) := by
    intro h
    have sub : m ⊆ q := by
      intro i hi
      by_contra hn
      simpa [top,hn] using h.2 i hi
    have := Finset.card_le_card sub
    omega
  have e₁ : opp (bot q) = top q := by
    funext i; by_cases h : i ∈ q <;> simp [opp, bot, top, h]
  have e₂ : opp (top q) = bot q := by
    funext i; by_cases h : i ∈ q <;> simp [opp, bot, top, h]
  simpa [step, e₁, e₂, term, wt, hb, ht] using hc q hq

theorem plateauStep {f : Cube I → ℝ} {p m t : Finset I} {a : ℝ}
    (hc : Corners f) (hd : Disjoint p m) (htp : Disjoint t p)
    (htm : Disjoint t m) (hl : Label f p m t a)
    (hk : p.card + m.card + t.card ≤ 8)
    (hn : singletonSum f ≤ singletonSum (step f p m t a)) :
    t = ∅ ∧ p.card = 4 ∧ m.card = 4 ∧ Corners (step f p m t a) ∧
      singletonSum (step f p m t a) = singletonSum f := by
  have e := step_score f p m t a hd htp htm
  have noGain := lossTest (singletonSum f) (singletonSum (step f p m t a))
    a (average (wt p m)) (direction p m t) (wt_pos p m hd) e hn
  rcases classifyLabel hc hd htp htm hl hk with rfl | ⟨h₁,ha⟩
  · simp only [Finset.card_empty, Nat.add_zero] at hk
    have dd : direction p m ∅ = (p.card : ℝ) - m.card := by simp [direction]
    have eb : p.card ≤ 3 → a = -1 := by
      intro h
      have v := hl _ (fitsBot (Finset.Subset.rfl : p ⊆ p) hd)
      simpa [character, (hc p h).1] using v.symm
    have et : m.card ≤ 3 → a = 1 := by
      intro h
      have v := hl _ (fitsTop (Finset.Subset.rfl : m ⊆ m) hd)
      simpa [character, (hc m h).2] using v.symm
    have hp : 4 ≤ p.card := by
      by_contra! h
      have ha := eb (by omega)
      have hm : 4 ≤ m.card := by
        by_contra! h'
        linarith only [ha, et (by omega)]
      have lt : (p.card : ℝ) < m.card := by exact_mod_cast (show p.card < m.card by omega)
      apply noGain
      rw [dd, ha]
      linarith only [lt]
    have hm : 4 ≤ m.card := by
      by_contra! h
      have ha := et (by omega)
      have lt : (m.card : ℝ) < p.card := by exact_mod_cast (show m.card < p.card by omega)
      apply noGain
      rw [dd, ha, one_mul]
      exact sub_pos.mpr lt
    have hp' : p.card = 4 := by omega
    have hm' : m.card = 4 := by omega
    refine ⟨rfl, hp', hm', preserves hc hp hm, ?_⟩
    simpa [direction, hp', hm'] using e
  · have ht : t ≠ ∅ := by rintro rfl; simp at h₁
    exact (noGain (by simp [direction, ht, h₁, ha])).elim

def Move (f g : Cube I → ℝ) : Prop :=
  ∃ (p m t : Finset I) (a : ℝ), Disjoint p m ∧ Disjoint t p ∧ Disjoint t m ∧
    Label f p m t a ∧ p.card + m.card + t.card ≤ 8 ∧
    g = step f p m t a ∧ singletonSum f ≤ singletonSum g

theorem plateauClosed {f g : Cube I → ℝ} (hc : Corners f)
    (path : Relation.ReflTransGen Move f g) :
    Corners g ∧ singletonSum g = singletonSum f := by
  induction path with
  | refl => exact ⟨hc,rfl⟩
  | tail _ h ih =>
    obtain ⟨p,m,t,a,hd,htp,htm,hl,hk,rfl,hn⟩ := h
    obtain ⟨_,_,_,hc',he⟩ := plateauStep ih.1 hd htp htm hl hk hn
    exact ⟨hc', he.trans ih.2⟩

end

def voters : Finset (Fin 16) := {0,1,2,3,4,5,6}

def majority (x : Cube (Fin 16)) : ℝ :=
  if 4 ≤ (voters.filter (fun i => x i = false)).card then 1 else -1

theorem majorityCorners : Corners majority := by
  intro q hq
  have hv : voters.card = 7 := by decide
  have hb : voters.filter (fun i => bot q i = false) ⊆ q := by
    intro i hi
    simpa [bot] using (Finset.mem_filter.mp hi).2
  have hb' := (Finset.card_le_card hb).trans hq
  have ht : voters.filter (fun i => top q i = false) = voters \ q := by
    ext i
    simp [top]
  have hs : voters ⊆ (voters \ q) ∪ q := by
    intro i hi
    by_cases h : i ∈ q <;> simp [hi,h]
  have hh := (Finset.card_le_card hs).trans (Finset.card_union_le (voters \ q) q)
  have ht' : 4 ≤ (voters \ q).card := by omega
  constructor
  · exact if_neg (by omega)
  · unfold majority
    rw [ht, if_pos ht']

theorem majorityPlateau {g : Cube (Fin 16) → ℝ}
    (path : Relation.ReflTransGen Move majority g) :
    Corners g ∧ singletonSum g = singletonSum majority :=
  plateauClosed majorityCorners path

end SepticPlateau
```
