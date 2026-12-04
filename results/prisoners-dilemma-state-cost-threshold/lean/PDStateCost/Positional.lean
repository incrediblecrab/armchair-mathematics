import PDStateCost.Basic

/-! # Positional (lasso) responses and the realization of simple cycles -/

open Finset

namespace PDStateCost


section Pos
variable (B : Machine)

/-- The opponent's next state when the response plays `pol y` at opponent state `y`. -/
def fstep (pol : B.Q → Act) (y : B.Q) : B.Q := B.trans y (pol y)

open Classical in
/-- The positional response to `B` with policy `pol`, restricted to the states it visits: a lasso
(simple entry path followed by a simple cycle) in `B`'s state graph. It ignores its input. -/
noncomputable def posM (pol : B.Q → Act) : Machine where
  Q := {y : B.Q // ∃ t, (fstep B pol)^[t] B.init = y}
  init := ⟨B.init, 0, rfl⟩
  out z := pol z.1
  trans z _ := ⟨fstep B pol z.1, z.2.elim fun t ht => ⟨t + 1, by
    rw [Function.iterate_succ_apply', ht]⟩⟩

abbrev PSet (pol : B.Q → Act) : B.Q → Prop := fun y => ∃ t, (fstep B pol)^[t] B.init = y

theorem run_posM (pol : B.Q → Act) (t : ℕ) :
    run (posM B pol) B t =
      ((⟨(fstep B pol)^[t] B.init, t, rfl⟩ : (posM B pol).Q), (fstep B pol)^[t] B.init) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, ih]
    refine Prod.ext ?_ ?_
    · apply Subtype.ext
      exact (Function.iterate_succ_apply' (fstep B pol) t B.init).symm
    · exact (Function.iterate_succ_apply' (fstep B pol) t B.init).symm

theorem stream₁_posM (G : Game) (pol : B.Q → Act) (t : ℕ) :
    stream₁ G (posM B pol) B t =
      G.u (pol ((fstep B pol)^[t] B.init)) (B.out ((fstep B pol)^[t] B.init)) := by
  show G.u ((posM B pol).out (run (posM B pol) B t).1) (B.out (run (posM B pol) B t).2) = _
  rw [run_posM]
  rfl

theorem posM_size_le (pol : B.Q → Act) : (posM B pol).size ≤ B.size :=
  Fintype.card_le_of_injective (fun z : (posM B pol).Q => Subtype.val (p := PSet B pol) z)
    (fun _ _ h => Subtype.ext h)

theorem posM_size_lt (pol : B.Q → Act) (y : B.Q) (hy : ∀ t, (fstep B pol)^[t] B.init ≠ y) :
    (posM B pol).size < B.size :=
  Fintype.card_lt_of_injective_not_surjective
    (fun z : (posM B pol).Q => Subtype.val (p := PSet B pol) z)
    (fun _ _ h => Subtype.ext h)
    (fun hs => by
      obtain ⟨z, hz⟩ := hs y
      obtain ⟨t, ht⟩ := Subtype.property (p := PSet B pol) z
      exact hy t (ht.trans hz))

end Pos

/-- A closed walk in the opponent's state graph: edges `(y, a)` go from `y` to `B.trans y a`. -/
structure CWalk (B : Machine) where
  L : ℕ
  pos : 0 < L
  e : ℕ → B.Q × Act
  per : ∀ t, e (t + L) = e t
  chain : ∀ t, B.trans (e t).1 (e t).2 = (e (t + 1)).1

/-- Total responder payoff along one period of the walk. -/
def CWalk.wt {B : Machine} (G : Game) (W : CWalk B) : ℝ :=
  ∑ j ∈ range W.L, G.u (W.e j).2 (B.out (W.e j).1)

/-- A simple cycle: no vertex repeats within one period. -/
def CWalk.Simple {B : Machine} (W : CWalk B) : Prop :=
  ∀ s t, s < W.L → t < W.L → (W.e s).1 = (W.e t).1 → s = t

/-- States of `B` reachable from its initial state under some sequence of inputs. -/
inductive Reach (B : Machine) : B.Q → Prop
  | init : Reach B B.init
  | step {y : B.Q} (a : Act) : Reach B y → Reach B (B.trans y a)

theorem sum_shift_periodic (f : ℕ → ℝ) (L : ℕ) (hf : ∀ t, f (t + L) = f t) (s : ℕ) :
    ∑ j ∈ range L, f (s + j) = ∑ j ∈ range L, f j := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 := Finset.sum_range_succ (fun j => f (s + j)) L
    have h2 := Finset.sum_range_succ' (fun j => f (s + j)) L
    have h3 : f (s + L) = f s := hf s
    have h4 : ∑ j ∈ range L, f (s + 1 + j) = ∑ j ∈ range L, f (s + (j + 1)) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      omega
    simp only [add_zero] at h1 h2
    rw [h4, ← ih]
    linarith

theorem cw_e_add_mul {B : Machine} (W : CWalk B) (r q : ℕ) :
    W.e (r + W.L * q) = W.e r := by
  induction q with
  | zero => simp
  | succ q ih => rw [mul_add_one, ← Nat.add_assoc, W.per, ih]

theorem cw_e_mod {B : Machine} (W : CWalk B) (j : ℕ) : W.e j = W.e (j % W.L) := by
  conv_lhs => rw [← Nat.mod_add_div j W.L]
  exact cw_e_add_mul W _ _

/-- The vertex set of a closed walk. -/
def OnW {B : Machine} (W : CWalk B) (y : B.Q) : Prop := ∃ j, j < W.L ∧ (W.e j).1 = y

/-- `reachIn W n y`: from `y`, the vertex set of `W` can be reached in at most `n` steps. -/
def reachIn {B : Machine} (W : CWalk B) : ℕ → B.Q → Prop
  | 0, y => OnW W y
  | n + 1, y => OnW W y ∨ ∃ a, reachIn W n (B.trans y a)

theorem reach_to {B : Machine} (W : CWalk B) {y : B.Q} (hy : Reach B y) :
    ∀ n, reachIn W n y → ∃ m, reachIn W m B.init := by
  induction hy with
  | init => exact fun n h => ⟨n, h⟩
  | step a _ ih =>
    intro n h
    apply ih (n + 1)
    simp only [reachIn]
    exact Or.inr ⟨a, h⟩

open Classical in
/-- The entry policy: follow `W` on its vertices, and elsewhere move one step closer to them. -/
noncomputable def rpol {B : Machine} (W : CWalk B) (y : B.Q) : Act :=
  if hS : OnW W y then (W.e (Classical.choose hS)).2
  else if h : ∃ n, reachIn W n y then
    (if h' : ∃ a, reachIn W (Nat.find h - 1) (B.trans y a) then Classical.choose h' else .C)
  else .C

theorem rpol_on {B : Machine} (W : CWalk B) (hs : W.Simple) (j : ℕ) :
    rpol W (W.e j).1 = (W.e j).2 := by
  have hj : OnW W (W.e j).1 := ⟨j % W.L, Nat.mod_lt _ W.pos, by rw [← cw_e_mod]⟩
  rw [rpol, dif_pos hj]
  have hc := Classical.choose_spec hj
  have hi : Classical.choose hj = j % W.L :=
    hs _ _ hc.1 (Nat.mod_lt _ W.pos) (by rw [hc.2, ← cw_e_mod])
  rw [hi, ← cw_e_mod]

open Classical in
theorem rpol_step {B : Machine} (W : CWalk B) {y : B.Q} (hS : ¬ OnW W y)
    (h : ∃ n, reachIn W n y) :
    reachIn W (Nat.find h - 1) (fstep B (rpol W) y) := by
  have hf := Nat.find_spec h
  have hpos : Nat.find h ≠ 0 := by
    intro h0
    rw [h0] at hf
    simp only [reachIn] at hf
    exact hS hf
  have hn : Nat.find h = (Nat.find h - 1) + 1 := by omega
  have hf' : reachIn W ((Nat.find h - 1) + 1) y := by rw [← hn]; exact hf
  simp only [reachIn] at hf'
  have hex : ∃ a, reachIn W (Nat.find h - 1) (B.trans y a) := hf'.resolve_left hS
  unfold fstep
  rw [rpol, dif_neg hS, dif_pos h, dif_pos hex]
  exact Classical.choose_spec hex

open Classical in
theorem reach_S {B : Machine} (W : CWalk B) :
    ∀ d (y : B.Q) (h : ∃ n, reachIn W n y), Nat.find h ≤ d →
      ∃ t, OnW W ((fstep B (rpol W))^[t] y) := by
  intro d
  induction d with
  | zero =>
    intro y h hd
    refine ⟨0, ?_⟩
    have hf := Nat.find_spec h
    have h0 : Nat.find h = 0 := by omega
    rw [h0] at hf
    simp only [reachIn] at hf
    exact hf
  | succ d ih =>
    intro y h hd
    by_cases hS : OnW W y
    · exact ⟨0, hS⟩
    · have hst := rpol_step W hS h
      have h2 : ∃ n, reachIn W n (fstep B (rpol W) y) := ⟨_, hst⟩
      have hle : Nat.find h2 ≤ d := by
        have := Nat.find_min' h2 hst
        omega
      obtain ⟨t, ht⟩ := ih _ h2 hle
      exact ⟨t + 1, ht⟩

theorem simple_realize {B : Machine} (G : Game) (W : CWalk B) (hs : W.Simple)
    (hr : ∀ t, Reach B (W.e t).1) :
    ∃ pol : B.Q → Act, payoff₁ G (posM B pol) B * W.L = W.wt G ∧
      ∀ t, pol (W.e t).1 = (W.e t).2 := by
  classical
  obtain ⟨m0, hm0⟩ : ∃ m, reachIn W m B.init :=
    reach_to W (hr 0) 0 (by simp only [reachIn]; exact ⟨0, W.pos, rfl⟩)
  obtain ⟨t1, ht1⟩ := reach_S W _ B.init ⟨m0, hm0⟩ le_rfl
  obtain ⟨s, -, hs1⟩ := ht1
  have horb : ∀ m, (fstep B (rpol W))^[t1 + m] B.init = (W.e (s + m)).1 := by
    intro m
    induction m with
    | zero => simpa using hs1.symm
    | succ m ih =>
      have e1 : t1 + (m + 1) = (t1 + m) + 1 := by omega
      have e2 : s + (m + 1) = (s + m) + 1 := by omega
      rw [e1, e2, Function.iterate_succ_apply', ih]
      show B.trans (W.e (s + m)).1 (rpol W (W.e (s + m)).1) = _
      rw [rpol_on W hs, W.chain]
  refine ⟨rpol W, ?_, fun t => rpol_on W hs t⟩
  have hstream : ∀ m, stream₁ G (posM B (rpol W)) B (t1 + m) =
      G.u (W.e (s + m)).2 (B.out (W.e (s + m)).1) := by
    intro m
    rw [stream₁_posM, horb, rpol_on W hs]
  have hper : SPer (stream₁ G (posM B (rpol W)) B) t1 W.L := by
    refine ⟨W.pos, fun t ht => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.add_assoc, hstream, hstream, ← Nat.add_assoc, W.per]
  rw [payoff₁_eq hper]
  unfold winAvg CWalk.wt
  have hsum : ∑ j ∈ range W.L, stream₁ G (posM B (rpol W)) B (t1 + j) =
      ∑ j ∈ range W.L, G.u (W.e j).2 (B.out (W.e j).1) := by
    rw [Finset.sum_congr rfl (fun j _ => hstream j)]
    exact sum_shift_periodic (fun j => G.u (W.e j).2 (B.out (W.e j).1)) W.L
      (fun t => by simp only [W.per]) s
  rw [hsum]
  have hL : (W.L : ℝ) ≠ 0 := by exact_mod_cast W.pos.ne'
  exact div_mul_cancel₀ _ hL

end PDStateCost
