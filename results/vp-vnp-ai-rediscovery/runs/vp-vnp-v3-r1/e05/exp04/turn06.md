```lean
section SharedLayout

variable {F V : Type} [Field F]
local notation "A" => MvPolynomial V F

def CutSeen (l : ℕ → A) (s : ℕ) : Set A := {q | ∃ i < s, l i = q}

def CutOp (S : Set A) (p : A) : Prop :=
  (∃ i : V, p = X i) ∨ (∃ a : F, p = C a) ∨
    (∃ a ∈ S, ∃ b ∈ S, p = a + b) ∨ (∃ a ∈ S, ∃ b ∈ S, p = a * b)

theorem cutOp_mono {S T : Set A} (h : S ⊆ T) {p : A} (hp : CutOp S p) :
    CutOp T p := by
  rcases hp with hx | hc | ⟨a, ha, b, hb, he⟩ | ⟨a, ha, b, hb, he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨a, h ha, b, h hb, he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, h ha, b, h hb, he⟩))

def CutPool (s : ℕ) (S : Set A) : Prop :=
  ∃ l : ℕ → A, (∀ k, CutOp (CutSeen l k) (l k)) ∧ S ⊆ CutSeen l s

theorem cutPool_mono {s t : ℕ} {S T : Set A} (h : CutPool s S) (hst : s ≤ t)
    (hTS : T ⊆ S) : CutPool t T := by
  obtain ⟨l, hl, hs⟩ := h
  refine ⟨l, hl, ?_⟩
  intro q hq
  obtain ⟨i, hi, he⟩ := hs (hTS hq)
  exact ⟨i, hi.trans_le hst, he⟩

theorem cutPool_push {s : ℕ} {S : Set A} (h : CutPool s S) {p : A}
    (hp : CutOp S p) : CutPool (s+1) (insert p S) := by
  obtain ⟨l, hl, hs⟩ := h
  let L (k : ℕ) := if k < s then l k else if k = s then p else C (0 : F)
  have prev {t : ℕ} (ht : t ≤ s) : CutSeen l t ⊆ CutSeen L t := by
    rintro q ⟨i, hi, he⟩
    exact ⟨i, hi, by simpa [L, hi.trans_le ht] using he⟩
  refine ⟨L, ?_, ?_⟩
  · intro k
    by_cases hk : k < s
    · rw [show L k = l k by simp [L, hk]]
      exact cutOp_mono (prev hk.le) (hl k)
    · by_cases he : k = s
      · subst k
        rw [show L s = p by simp [L]]
        exact cutOp_mono (hs.trans (prev le_rfl)) hp
      · exact Or.inr (Or.inl ⟨0, by simp [L, hk, he]⟩)
  · intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact ⟨s, Nat.lt_succ_self _, by simp [L]⟩
    · obtain ⟨i, hi, ei⟩ := prev le_rfl (hs hq)
      exact ⟨i, by omega, ei⟩

theorem cutPool_output {s : ℕ} {S : Set A} (h : CutPool s S) {p : A}
    (hp : p ∈ S) : Computes p s := by
  obtain ⟨l, hl, hs⟩ := h
  refine ⟨l, ?_, hs hp⟩
  intro k _
  rcases hl k with hx | hc |
    ⟨a, ⟨i, hi, ei⟩, b, ⟨j, hj, ej⟩, he⟩ | ⟨a, ⟨i, hi, ei⟩, b, ⟨j, hj, ej⟩, he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simpa [ei, ej] using he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simpa [ei, ej] using he⟩))

inductive CutExpr (S : Set A) where
  | ref : S → CutExpr S
  | var : V → CutExpr S
  | lit : F → CutExpr S
  | add : CutExpr S → CutExpr S → CutExpr S
  | mul : CutExpr S → CutExpr S → CutExpr S

namespace CutExpr

variable {S : Set A}

def val : CutExpr S → A
  | .ref a => a.val
  | .var x => X x
  | .lit c => C c
  | .add p q => val p + val q
  | .mul p q => val p * val q

def cost : CutExpr S → ℕ
  | .ref _ => 0
  | .var _ | .lit _ => 1
  | .add p q | .mul p q => cost p + cost q + 1

theorem build (p : CutExpr S) {T : Set A} {n : ℕ} (hST : S ⊆ T) (h : CutPool n T) :
    CutPool (n+p.cost) (insert p.val T) := by
  induction p generalizing n T with
  | ref a =>
    exact cutPool_mono h (by simp [cost]) (Set.insert_subset (hST a.property) (fun _ hx => hx))
  | var x => exact cutPool_push h (Or.inl ⟨x, rfl⟩)
  | lit c => exact cutPool_push h (Or.inr (Or.inl ⟨c, rfl⟩))
  | add p q ih jh =>
    have h₁ := ih hST h
    have h₂ := jh (hST.trans (Set.subset_insert _ _)) h₁
    have h₃ := cutPool_push h₂ (p := p.val + q.val) (Or.inr (Or.inr (Or.inl
      ⟨p.val, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
       q.val, Set.mem_insert _ _, rfl⟩)))
    exact cutPool_mono h₃ (by simp [cost, Nat.add_assoc])
      (Set.insert_subset (Set.mem_insert _ _) (by intro a ha; simp [ha]))
  | mul p q ih jh =>
    have h₁ := ih hST h
    have h₂ := jh (hST.trans (Set.subset_insert _ _)) h₁
    have h₃ := cutPool_push h₂ (p := p.val * q.val) (Or.inr (Or.inr (Or.inr
      ⟨p.val, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
       q.val, Set.mem_insert _ _, rfl⟩)))
    exact cutPool_mono h₃ (by simp [cost, Nat.add_assoc])
      (Set.insert_subset (Set.mem_insert _ _) (by intro a ha; simp [ha]))

end CutExpr

def CutPast (x : ℕ → A) (t : ℕ) : Set A := {p | ∃ i < t, x i = p}

theorem cut_schedule (x : ℕ → A) (N B : ℕ)
    (step : ∀ i < N, ∃ e : CutExpr (CutPast x i), e.val = x i ∧ e.cost ≤ B) :
    CutPool (N*B) (CutPast x N) := by
  induction N with
  | zero =>
    refine ⟨fun _ => C 0, fun _ => Or.inr (Or.inl ⟨0, rfl⟩), ?_⟩
    rintro p ⟨i, hi, _⟩
    omega
  | succ k ih =>
    obtain ⟨e, he, hb⟩ := step k (by omega)
    have h := ih (fun i hi => step i (by omega))
    have hg := e.build (fun _ hx => hx) h
    refine cutPool_mono hg (by rw [Nat.succ_mul]; omega) ?_
    rintro p ⟨i, hi, rfl⟩
    by_cases hki : i = k
    · subst i
      exact Set.mem_insert_iff.mpr (Or.inl he.symm)
    · exact Set.mem_insert_of_mem _ ⟨i, by omega, rfl⟩

theorem cut_cubic_simulation (x : ℕ → A) (s w : ℕ)
    (step : ∀ i < s*w, ∃ e : CutExpr (CutPast x i),
      e.val = x i ∧ e.cost ≤ 5*(w+1)^2) {k : ℕ} (hk : k < s*w) :
    Computes (x k) (5*s*(w+1)^3) := by
  have h := cut_schedule x (s*w) (5*(w+1)^2) step
  have hcost : s*w*(5*(w+1)^2) ≤ 5*s*(w+1)^3 := by
    calc
      _ ≤ s*(w+1)*(5*(w+1)^2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
      _ = _ := by ring
  exact cutPool_output (cutPool_mono h hcost (fun _ hx => hx)) ⟨k, hk, rfl⟩

end SharedLayout
```
