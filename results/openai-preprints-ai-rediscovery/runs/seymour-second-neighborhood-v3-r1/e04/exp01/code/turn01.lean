import Mathlib

namespace Problem

structure IsOriented {V : Type} (r : V → V → Prop) : Prop where
  loopless : ∀ v, ¬ r v v
  asymmetric : ∀ {u v}, r u v → ¬ r v u

noncomputable def firstNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (r v)

noncomputable def secondNeighbors {V : Type} [Fintype V] (r : V → V → Prop) (v : V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun w =>
    w ≠ v ∧ ¬ r v w ∧ ∃ u, r v u ∧ r u w)

def P : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop), IsOriented r →
    ∃ v, (firstNeighbors r v).card ≤ (secondNeighbors r v).card


-- from e01/library/l00
namespace Problem

noncomputable def signedNeighbor {V : Type} [Fintype V]
    (r : V → V → Prop) (i j : V) : ℤ := by
  classical
  exact (if j ∈ firstNeighbors r i then 1 else 0) -
    (if j ∈ secondNeighbors r i then 1 else 0)

theorem signedNeighbor_row {V : Type} [Fintype V]
    (r : V → V → Prop) (i : V) :
    (∑ j, signedNeighbor r i j) =
      ((firstNeighbors r i).card : ℤ) - (secondNeighbors r i).card := by
  classical
  have hf (s : Finset V) : Finset.univ.filter (fun j => j ∈ s) = s := by
    ext j
    simp
  simp only [signedNeighbor, Finset.sum_sub_distrib, ← Finset.sum_filter,
    hf, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem secondNeighbors_pullback {V W : Type} [Fintype V] [Fintype W]
    {r : V → V → Prop} (h : IsOriented r) {p : W → V}
    (hp : Function.Surjective p) (a b : W) :
    b ∈ secondNeighbors (fun u v => r (p u) (p v)) a ↔
      p b ∈ secondNeighbors r (p a) := by
  classical
  simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, hab, c, hac, hcb⟩
    refine ⟨?_, hab, p c, hac, hcb⟩
    intro he
    exact h.asymmetric hac (by simpa only [he] using hcb)
  · rintro ⟨hne, hab, k, hak, hkb⟩
    obtain ⟨c, rfl⟩ := hp k
    exact ⟨fun he => hne (congrArg p he), hab, c, hak, hkb⟩

theorem good_of_blowup_dual {V W : Type} [Fintype V] [Fintype W]
    {r : V → V → Prop} (h : IsOriented r) {p : W → V}
    (hp : Function.Surjective p) (y : V → ℤ)
    (hy : ∀ i, 0 ≤ y i) (hpos : ∃ i, 0 < y i)
    (hd : ∀ j, (∑ i, y i * signedNeighbor r i j) ≤ 0) :
    ∃ a : W,
      (firstNeighbors (fun u v => r (p u) (p v)) a).card ≤
      (secondNeighbors (fun u v => r (p u) (p v)) a).card := by
  classical
  let R : W → W → Prop := fun u v => r (p u) (p v)
  change ∃ a, (firstNeighbors R a).card ≤ (secondNeighbors R a).card
  by_contra! hbad
  have gaps (i : V) : 0 < ∑ b : W, signedNeighbor r i (p b) := by
    obtain ⟨a, rfl⟩ := hp i
    have e (b : W) : signedNeighbor R a b = signedNeighbor r (p a) (p b) := by
      simp only [R, signedNeighbor, secondNeighbors_pullback h hp a b,
        firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    simp_rw [← e]
    rw [signedNeighbor_row]
    exact sub_pos.mpr (by exact_mod_cast hbad a)
  obtain ⟨i, hi⟩ := hpos
  have hsum : 0 < ∑ j : V, y j * (∑ b : W, signedNeighbor r j (p b)) :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hy j) (gaps j).le)
      ⟨i, Finset.mem_univ _, mul_pos hi (gaps i)⟩
  simp_rw [Finset.mul_sum] at hsum
  rw [Finset.sum_comm] at hsum
  exact (not_lt_of_ge (Finset.sum_nonpos (fun b _ => hd (p b)))) hsum

end Problem

-- from e01/library/l01
namespace Problem

theorem clone_cardinalities {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) (x : V → ℕ) (hx : ∀ i, 0 < x i)
    (a : Σ i : V, Fin (x i)) :
    let R := fun b c : (Σ i : V, Fin (x i)) => r b.1 c.1
    (firstNeighbors R a).card = (firstNeighbors r a.1).sum x ∧
    (secondNeighbors R a).card = (secondNeighbors r a.1).sum x := by
  classical
  let R := fun b c : (Σ i : V, Fin (x i)) => r b.1 c.1
  let blocks (s : Finset V) := s.sigma fun i => (Finset.univ : Finset (Fin (x i)))
  change (firstNeighbors R a).card = _ ∧ (secondNeighbors R a).card = _
  have count (s : Finset V) : (blocks s).card = s.sum x := by
    simp [blocks, Finset.card_sigma]
  have ef : firstNeighbors R a = blocks (firstNeighbors r a.1) := by
    apply Finset.ext
    rintro ⟨j, k⟩
    simp [firstNeighbors, blocks, R]
  have es : secondNeighbors R a = blocks (secondNeighbors r a.1) := by
    apply Finset.ext
    rintro ⟨j, k⟩
    simp only [blocks, Finset.mem_sigma, secondNeighbors, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true, R]
    constructor
    · rintro ⟨_, hn, b, hab, hbj⟩
      refine ⟨?_, hn, b.1, hab, hbj⟩
      intro he
      exact hr.asymmetric hab (by simpa only [he] using hbj)
    · rintro ⟨hne, hn, i, hai, hij⟩
      exact ⟨fun he => hne (congrArg (fun b : (Σ j : V, Fin (x j)) => b.1) he),
        hn, ⟨i, ⟨0, hx i⟩⟩, hai, hij⟩
  rw [ef, es]
  exact ⟨count _, count _⟩

theorem P_iff_positive_weights :
    P ↔ ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop),
      IsOriented r → ∀ x : V → ℕ, (∀ i, 0 < x i) →
      ∃ i, (firstNeighbors r i).sum x ≤ (secondNeighbors r i).sum x := by
  classical
  constructor
  · intro hp V _ _ r hr x hx
    let W := Σ i : V, Fin (x i)
    let p : W → V := fun b => b.1
    let R : W → W → Prop := fun b c => r (p b) (p c)
    letI : Nonempty W := ⟨⟨Classical.choice ‹Nonempty V›, ⟨0, hx _⟩⟩⟩
    have hR : IsOriented R :=
      ⟨fun b => hr.loopless (p b), fun {_ _} hbc => hr.asymmetric hbc⟩
    obtain ⟨a, ha⟩ := hp W R hR
    obtain ⟨ef, es⟩ := clone_cardinalities hr x hx a
    refine ⟨p a, ?_⟩
    calc
      _ = (firstNeighbors R a).card := ef.symm
      _ ≤ (secondNeighbors R a).card := ha
      _ = _ := es
  · intro hw V _ _ r hr
    obtain ⟨i, hi⟩ := hw V r hr (fun _ => 1) (fun _ => by decide)
    exact ⟨i, by simpa [Finset.sum_const] using hi⟩

theorem notP_of_weighted_gap {V : Type} [Fintype V] [Nonempty V]
    {r : V → V → Prop} (hr : IsOriented r) (x : V → ℕ)
    (hx : ∀ i, 0 < x i)
    (hgap : ∀ i, (secondNeighbors r i).sum x < (firstNeighbors r i).sum x) :
    ¬ P := by
  intro hp
  obtain ⟨i, hi⟩ := P_iff_positive_weights.mp hp V r hr x hx
  exact (not_lt_of_ge hi) (hgap i)

end Problem

-- from e02/library/l00
namespace HallPaley

abbrev X := Fin 10

def r (a b : X) : Prop :=
  (b.val + 11 - a.val) % 11 ∈ ({1, 3, 4, 5, 9} : Finset ℕ)

instance (a b : X) : Decidable (r a b) := by
  unfold r
  infer_instance

def F (v : X) : Finset X := Finset.univ.filter (r v)

def ball (U : Finset X) : Finset X := U ∪ U.biUnion F

def H : Finset X := {0, 2, 3, 4, 8}

def tri : Finset X := {0, 3, 8}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem strict_hall :
    ∀ v ∈ H, ∀ U ∈ (F v).powerset, U.Nonempty → U ≠ F v →
      2 * U.card < (ball U).card := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cycle_data :
    r 0 3 ∧ r 3 8 ∧ r 8 0 ∧ tri ⊆ H ∧
    (∀ v ∈ H, ∀ x ∈ F v, ball ((F v).erase x) = ball (F v)) ∧
    (∀ w : X, ∃ v ∈ H, w ∈ F v) ∧
    (2 ∈ H \ tri ∧ 2 * ((F 2) \ tri).card ≤ ((ball ((F 2) \ tri)) \ tri).card) := by
  decide

end HallPaley

namespace MixedPruning

variable {I : Type} [Fintype I]

def act (A : I → I → ℚ) (x : I → ℚ) (i : I) : ℚ :=
  ∑ j, A i j * x j

def NoBad (A : I → I → ℚ) : Prop :=
  ¬ ∃ x : I → ℚ, (∀ i, 0 < x i) ∧ ∀ i, 0 < act A x i

theorem single_tail_test {N : I → I → ℚ} {v : I} {w z : I → ℚ}
    (hN : NoBad N) (hw : ∀ i, 0 < w i)
    (hwN : ∀ i, i ≠ v → 0 < act N w i)
    (hz : ∀ i, 0 ≤ z i)
    (hzN : ∀ i, i ≠ v → 0 ≤ act N z i) :
    act N z v ≤ 0 := by
  classical
  by_contra! h
  let c := act N z v
  let d := |act N w v| + 1
  have hc : 0 < c := h
  have hd : 0 < d := by dsimp [d]; positivity
  have hdv : 0 < act N w v + d := by
    dsimp [d]
    linarith [neg_abs_le (act N w v)]
  let x : I → ℚ := fun i => c * w i + d * z i
  have eval_x (i : I) : act N x i = c * act N w i + d * act N z i := by
    simp only [act, x, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
  apply hN
  refine ⟨x, fun i => add_pos_of_pos_of_nonneg (mul_pos hc (hw i))
    (mul_nonneg hd.le (hz i)), ?_⟩
  intro i
  by_cases hi : i = v
  · subst i
    calc
      0 < c * (act N w v + d) := mul_pos hc hdv
      _ = act N x v := by rw [eval_x]; dsimp [c]; ring
  · rw [eval_x]
    exact add_pos_of_pos_of_nonneg (mul_pos hc (hwN i hi))
      (mul_nonneg hd.le (hzN i hi))

theorem one_tail_mixed {M N D B : I → I → ℚ} {v : I} {w β : I → ℚ}
    (hMB : ∀ (t : I → ℚ) i, act M (act B t) i = t i)
    (hD : ∀ i j, D i j = M i j - N i j)
    (hout : ∀ i, i ≠ v → ∀ j, D i j ≤ 0)
    (hw : ∀ i, 0 < w i) (hMw : ∀ i, 0 < act M w i)
    (hN : NoBad N) (hβ : ∀ i, 0 ≤ β i)
    (hcut : ∀ i, β i ≤ act B (act D β) i) :
    act D β v ≤ act D (act B (act D β)) v := by
  classical
  let z := act B (act D β)
  have diff (t : I → ℚ) (i : I) :
      act D t i = act M t i - act N t i := by
    simp only [act, hD, sub_mul, Finset.sum_sub_distrib]
  have nz (i : I) : act N z i = act D β i - act D z i := by
    have h := hMB (act D β) i
    change act M z i = act D β i at h
    linarith [diff z i]
  have dw (i : I) (hi : i ≠ v) : act D w i ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    exact mul_nonpos_of_nonpos_of_nonneg (hout i hi j) (hw j).le
  have dz (i : I) (hi : i ≠ v) : act D z i ≤ act D β i := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonpos_left (hcut j) (hout i hi j)
  have ht := single_tail_test (N := N) (v := v) (w := w) (z := z) hN hw
    (fun i hi => by linarith [diff w i, dw i hi, hMw i])
    (fun i => (hβ i).trans (hcut i))
    (fun i hi => by rw [nz]; exact sub_nonneg.mpr (dz i hi))
  change act D β v ≤ act D z v
  linarith [nz v]

theorem single_arc_mixed [DecidableEq I] {M N D B : I → I → ℚ}
    {v u : I} {w : I → ℚ}
    (hMB : ∀ (t : I → ℚ) i, act M (act B t) i = t i)
    (hD : ∀ i j, D i j = M i j - N i j)
    (hout : ∀ i, i ≠ v → ∀ j, D i j ≤ 0)
    (hw : ∀ i, 0 < w i) (hMw : ∀ i, 0 < act M w i)
    (hN : NoBad N)
    (hcut : ∀ i, (if i = u then (1 : ℚ) else 0) ≤ act B (fun k => D k u) i) :
    D v u ≤ act D (act B (fun k => D k u)) v := by
  let e : I → ℚ := fun j => if j = u then 1 else 0
  have he (j : I) : 0 ≤ e j := by dsimp [e]; split <;> norm_num
  have hDe : act D e = fun k => D k u := by
    funext k
    simp [act, e, mul_ite]
  have hcut' (i : I) : e i ≤ act B (act D e) i := by
    rw [hDe]
    exact hcut i
  simpa only [hDe] using
    (one_tail_mixed hMB hD hout hw hMw hN he hcut')

end MixedPruning



end Problem
