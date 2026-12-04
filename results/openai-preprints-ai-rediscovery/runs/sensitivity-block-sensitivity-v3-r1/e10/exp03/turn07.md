```lean
namespace SwitchedRows

abbrev V := ℝ × ℝ

noncomputable section

def c : ℝ := 51/20

theorem growth_sq : (13/2 : ℝ) < c^2 := by norm_num [c]

-- False selects a false row with three up-crossings. True selects a
-- pinned true edge with three up-crossings and its two down-crossings.
def step : Bool → V → V
  | false, (x,y) => (3*x, 2*y)
  | true, (x,y) => (max (2*x) y, 3*x + 2*y)

def Admissible (F : V → V) : Prop :=
  ∀ p, 0 ≤ p → ∃ b, step b p ≤ F p

def dil (k : ℝ) (p : V) : V := (k*p.1, k*p.2)

inductive Ray where
  | e | b | ba | bb | bba | bbaa | bbab | bbaba

def pt : Ray → V
  | .e => (1,0)
  | .b => (2/c,3/c)
  | .ba => (6/c^2,6/c^2)
  | .bb => (4/c^2,12/c^2)
  | .bba => (12/c^3,24/c^3)
  | .bbaa => (36/c^4,48/c^4)
  | .bbab => (24/c^4,84/c^4)
  | .bbaba => (72/c^5,168/c^5)

def dest (b : Bool) (i : Ray) : Ray :=
  match i with
  | .e => if b then .b else .e
  | .b => if b then .bb else .ba
  | .ba => if b then .bba else .e
  | .bb => if b then .bb else .bba
  | .bba => if b then .bbab else .bbaa
  | .bbaa => if b then .bb else .e
  | .bbab => if b then .bb else .bbaba
  | .bbaba => if b then .bbab else .b

theorem certificate (b : Bool) (i : Ray) :
    dil c (pt (dest b i)) ≤ step b (pt i) := by
  cases b <;> cases i <;> constructor <;>
    norm_num [dil, c, pt, step, dest, max_def]

private theorem positive_ray (i : Ray) :
    (1/2 : ℝ) ≤ (pt i).1 ∧ 0 ≤ (pt i).2 := by
  cases i <;> constructor <;> norm_num [pt, c]

private theorem mono_step (b : Bool) : Monotone (step b) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have hx : x ≤ u := h.1
  have hy : y ≤ v := h.2
  cases b
  · exact ⟨mul_le_mul_of_nonneg_left hx (by norm_num),
           mul_le_mul_of_nonneg_left hy (by norm_num)⟩
  · exact ⟨max_le_max (mul_le_mul_of_nonneg_left hx (by norm_num)) hy,
           add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num))
             (mul_le_mul_of_nonneg_left hy (by norm_num))⟩

private theorem scale_step (b : Bool) (k : ℝ) (hk : 0 ≤ k) (p : V) :
    dil k (step b p) = step b (dil k p) := by
  obtain ⟨x,y⟩ := p
  cases b
  · apply Prod.ext <;> dsimp [dil, step] <;> ring
  · apply Prod.ext
    · change k * max (2*x) y = max (2*(k*x)) (k*y)
      by_cases h : 2*x ≤ y
      · have h' : 2*(k*x) ≤ k*y := by
          nlinarith only [mul_le_mul_of_nonneg_left h hk]
        rw [max_eq_right h, max_eq_right h']
      · have hy : y ≤ 2*x := le_of_lt (lt_of_not_ge h)
        have h' : k*y ≤ 2*(k*x) := by
          nlinarith only [mul_le_mul_of_nonneg_left hy hk]
        rw [max_eq_left hy, max_eq_left h']
    · change k*(3*x+2*y) = 3*(k*x)+2*(k*y)
      ring

theorem advance (F : V → V) (hf : Admissible F) (p : V) (k : ℝ)
    (i : Ray) (hk : 0 ≤ k) (hi : dil k (pt i) ≤ p) :
    ∃ j, dil (c*k) (pt j) ≤ F p := by
  obtain ⟨hx,hy⟩ := positive_ray i
  have hp : (0 : V) ≤ dil k (pt i) :=
    ⟨mul_nonneg hk (by linarith), mul_nonneg hk hy⟩
  obtain ⟨b,hb⟩ := hf p (hp.trans hi)
  refine ⟨dest b i, ?_⟩
  calc
    dil (c*k) (pt (dest b i)) = dil k (dil c (pt (dest b i))) := by
      apply Prod.ext <;> dsimp [dil] <;> ring
    _ ≤ dil k (step b (pt i)) :=
      ⟨mul_le_mul_of_nonneg_left (certificate b i).1 hk,
       mul_le_mul_of_nonneg_left (certificate b i).2 hk⟩
    _ = step b (dil k (pt i)) := scale_step b k hk _
    _ ≤ step b p := mono_step b hi
    _ ≤ F p := hb

private theorem chain (L : List (V → V)) :
    ∀ (_ : ∀ F ∈ L, Admissible F) (p : V) (k : ℝ) (i : Ray),
      0 ≤ k → dil k (pt i) ≤ p →
      ∃ j, dil (c^L.length*k) (pt j) ≤ L.foldl (fun v F => F v) p := by
  induction L with
  | nil =>
    intro _ p k i _ hi
    exact ⟨i, by simpa using hi⟩
  | cons F L ih =>
    intro hL p k i hk hi
    obtain ⟨j,hj⟩ := advance F (hL F (by simp)) p k i hk hi
    obtain ⟨s,hs⟩ := ih (fun G hG => hL G (List.mem_cons_of_mem _ hG)) (F p)
      (c*k) j (mul_nonneg (by norm_num [c]) hk) hj
    exact ⟨s, by simpa only [List.length_cons, pow_succ, mul_assoc, List.foldl_cons] using hs⟩

-- Arbitrary switching, not just period-two words. Only the two coarse
-- alternatives in `step` are required; there is no composited table.
theorem word_growth (L : List (V → V)) (hL : ∀ F ∈ L, Admissible F)
    (p : V) (hp : 0 ≤ p) :
    (c^L.length*p.1)/2 ≤ (L.foldl (fun v F => F v) p).1 := by
  have init : dil p.1 (pt .e) ≤ p := by
    constructor
    · simp [dil, pt]
    · simpa [dil, pt] using (show 0 ≤ p.2 from hp.2)
  obtain ⟨j,hj⟩ := chain L hL p p.1 .e hp.1 init
  have h := hj.1
  change c^L.length*p.1*(pt j).1 ≤ _ at h
  have h' := mul_le_mul_of_nonneg_left (positive_ray j).1
    (mul_nonneg (pow_nonneg (show 0 ≤ c by norm_num [c]) L.length)
      (show 0 ≤ p.1 from hp.1))
  linarith only [h, h']

end

end SwitchedRows
```
