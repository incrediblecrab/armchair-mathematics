```lean
namespace SepticFaces

abbrev I := Fin 16

def bot (p : Finset I) : Cube I := fun i => decide (i ∉ p)
def top (m : Finset I) : Cube I := fun i => decide (i ∈ m)

def Corners (f : Cube I → ℝ) : Prop :=
  ∀ u : Finset I, u.card ≤ 3 → f (bot u) = -1 ∧ f (top u) = 1

def Fits (p m : Finset I) (x : Cube I) : Prop :=
  (∀ i ∈ p, x i = false) ∧ (∀ i ∈ m, x i = true)

def Labelled (f : Cube I → ℝ) (p m t : Finset I) (a : ℝ) : Prop :=
  ∀ x, Fits p m x → f x = a * character t x

private theorem fitsBot {p m q : Finset I} (hs : p ⊆ q) (hd : Disjoint q m) :
    Fits p m (bot q) := by
  constructor
  · intro i hi
    simp [bot, hs hi]
  · intro i hi
    have hn : i ∉ q := fun h => Finset.disjoint_left.mp hd h hi
    simp [bot, hn]

private theorem fitsTop {p m q : Finset I} (hs : m ⊆ q) (hd : Disjoint p q) :
    Fits p m (top q) := by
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
    (hl : Labelled f p m t a) (ht : t.Nonempty) :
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
    (hl : Labelled f p m t a) (hk : p.card + m.card + t.card ≤ 8) :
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

end SepticFaces
```
