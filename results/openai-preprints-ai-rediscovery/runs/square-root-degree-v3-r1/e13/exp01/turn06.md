```lean
namespace PermutationFlag

abbrev State := Fin 3
abbrev Row := State → ℤ
abbrev Layer := State × Bool

def pull (l : Layer) (j : State) : State :=
  if l.2 then l.1 - j else l.1 + j

def move (l : Layer) (b : Bool) (r : Row) : Row :=
  fun j => r j + (if b then -r (pull l j) else r (pull l j))

def ray (a : State) (p : Bool) : Row := fun j =>
  if p then (if j = a then 0 else if j = a+1 then 1 else -1)
  else (if j = a then 2 else -1)

def scale (c : ℤ) (r : Row) : Row := fun j => c * r j

def factor (a : State) (p : Bool) (r : Row) : ℤ :=
  r (a+1) * ray a p (a+1)

def Matches (a : State) (p : Bool) (r : Row) : Prop :=
  factor a p r ≠ 0 ∧ ∀ j, r j = factor a p r * ray a p j

def Triple (x y z : Row) : Prop :=
  ∃ (a : State) (u v : Bool),
    Matches a u x ∧ Matches a v y ∧ Matches a (Bool.xor u v) z

private theorem nonzero_coord {r : Row} (hr : r ≠ 0) : ∃ j, r j ≠ 0 := by
  by_contra! h
  exact hr (funext h)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem local_table :
    ∀ (k : Fin 3) (e : Bool) (a : Fin 3) (u v b c : Bool),
      (∃ i : Fin 3, move (k,e) b (ray a u) i ≠ 0) →
      (∃ j : Fin 3, move (k,e) c (ray a v) j ≠ 0) →
      Triple (move (k,e) b (ray a u)) (move (k,e) c (ray a v))
        (move (k,e) (Bool.xor b c) (ray a (Bool.xor u v))) := by
  unfold Triple Matches
  decide +kernel

private theorem scale_match {a : State} {p : Bool} {v : Row} {c : ℤ}
    (h : Matches a p v) (hc : c ≠ 0) : Matches a p (scale c v) := by
  have he : factor a p (scale c v) = c * factor a p v := by
    simp only [scale, factor, mul_assoc]
  refine ⟨by rw [he]; exact mul_ne_zero hc h.1, ?_⟩
  intro j
  change c * v j = factor a p (scale c v) * ray a p j
  rw [he, h.2 j, mul_assoc]

private theorem move_scale (l : Layer) (b : Bool) (c : ℤ) (v : Row) :
    move l b (scale c v) = scale c (move l b v) := by
  funext j
  cases b <;> simp [move, scale] <;> ring

private theorem advance {l : Layer} {b c : Bool} {x y z : Row}
    (h : Triple x y z) (hnx : move l b x ≠ 0) (hny : move l c y ≠ 0) :
    Triple (move l b x) (move l c y) (move l (Bool.xor b c) z) := by
  obtain ⟨a,u,v,hx,hy,hz⟩ := h
  have ex : x = scale (factor a u x) (ray a u) := funext hx.2
  have ey : y = scale (factor a v y) (ray a v) := funext hy.2
  have ez : z = scale (factor a (Bool.xor u v) z) (ray a (Bool.xor u v)) :=
    funext hz.2
  have nx : move l b (ray a u) ≠ 0 := by
    intro bad
    apply hnx
    rw [ex, move_scale, bad]
    funext j
    simp [scale]
  have ny : move l c (ray a v) ≠ 0 := by
    intro bad
    apply hny
    rw [ey, move_scale, bad]
    funext j
    simp [scale]
  obtain ⟨a',u',v',h₁,h₂,h₃⟩ := local_table l.1 l.2 a u v b c
    (nonzero_coord nx) (nonzero_coord ny)
  refine ⟨a',u',v',?_,?_,?_⟩
  · rw [ex, move_scale]
    exact scale_match h₁ hx.1
  · rw [ey, move_scale]
    exact scale_match h₂ hy.1
  · rw [ez, move_scale]
    exact scale_match h₃ hz.1

def centeredRow {ι : Type*} (start : State) :
    List (ι × Layer) → (ι → Bool) → Row
  | [], _ => ray start false
  | l :: ls, s => move l.2 (s l.1) (centeredRow start ls s)

private theorem initial : ∀ a : State,
    Triple (ray a false) (ray a false) (ray a false) := by
  unfold Triple Matches
  decide +kernel

theorem row_flag {ι : Type*} (start : State) (ls : List (ι × Layer))
    (s t : ι → Bool) :
    centeredRow start ls s ≠ 0 → centeredRow start ls t ≠ 0 →
    Triple (centeredRow start ls s) (centeredRow start ls t)
      (centeredRow start ls (fun i => Bool.xor (s i) (t i))) := by
  induction ls with
  | nil => exact fun _ _ => initial start
  | cons l ls ih =>
    intro hs ht
    have back (q : ι → Bool) (h : centeredRow start (l :: ls) q ≠ 0) :
        centeredRow start ls q ≠ 0 := by
      intro hz
      apply h
      funext j
      simp [centeredRow, hz, move]
    exact advance (l := l.2) (b := s l.1) (c := t l.1)
      (ih (back s hs) (back t ht)) hs ht

def readSign (h : State → Bool) (r : Row) : ℤ :=
  ∑ i, (if h i then (-1 : ℤ) else 1) * r i

private theorem read_match {a : State} {p : Bool} {r : Row}
    (h : State → Bool) (hm : Matches a p r) :
    readSign h r = factor a p r * readSign h (ray a p) := by
  unfold readSign
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hm.2 i]
  ring

private theorem terminal_table :
    ∀ (a : State) (u v : Bool) (h : State → Bool),
      readSign h (ray a u) ≠ 0 → readSign h (ray a v) ≠ 0 →
      readSign h (ray a (Bool.xor u v)) ≠ 0 := by
  decide +kernel

theorem centered_support_xor {ι : Type*} (start : State) (ls : List (ι × Layer))
    (h : State → Bool) (s t : ι → Bool)
    (hs : readSign h (centeredRow start ls s) ≠ 0)
    (ht : readSign h (centeredRow start ls t) ≠ 0) :
    readSign h (centeredRow start ls (fun i => Bool.xor (s i) (t i))) ≠ 0 := by
  have nz (r : Row) (hr : readSign h r ≠ 0) : r ≠ 0 := by
    rintro rfl
    exact hr (by simp [readSign])
  obtain ⟨a,u,v,hu,hv,hw⟩ := row_flag start ls s t (nz _ hs) (nz _ ht)
  rw [read_match h hu] at hs
  rw [read_match h hv] at ht
  rw [read_match h hw]
  exact mul_ne_zero hw.1 (terminal_table a u v h
    (right_ne_zero_of_mul hs) (right_ne_zero_of_mul ht))

theorem active_mask {ι : Type*} [DecidableEq ι] (start : State)
    (ls : List (ι × Layer)) (h : State → Bool) (s : Finset ι)
    (hne : s.Nonempty)
    (hs : ∀ i ∈ s, readSign h (centeredRow start ls (fun j => decide (j = i))) ≠ 0) :
    readSign h (centeredRow start ls (fun j => decide (j ∈ s))) ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    have H := hs a (Finset.mem_insert_self a s)
    by_cases he : s.Nonempty
    · have J := ih he (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      have K := centered_support_xor start ls h _ _ H J
      have eq : (fun j => Bool.xor (decide (j = a)) (decide (j ∈ s))) =
          (fun j => decide (j ∈ insert a s)) := by
        funext j
        by_cases hj : j = a
        · subst j
          simp [ha]
        · simp [hj]
      rwa [eq] at K
    · have h0 := Finset.not_nonempty_iff_eq_empty.mp he
      subst s
      simpa using H

end PermutationFlag
```
