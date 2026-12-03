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

namespace NestedTriangles
open _root_.Problem.Problem

abbrev Wrap (I : Type) := Option (Option I)

def edge {I : Type} (r : I → I → Prop) : Wrap I → Wrap I → Prop
  | none, some (some _) => True
  | some (some _), some none => True
  | some none, none => True
  | some (some i), some (some j) => r i j
  | _, _ => False

def sec {I : Type} [Fintype I] (r : I → I → Prop) : Wrap I → Wrap I → Prop
  | none, some none => True
  | some none, some (some _) => True
  | some (some _), none => True
  | some (some i), some (some j) => j ∈ secondNeighbors r i
  | _, _ => False

private theorem existsWrap {I : Type} (q : Wrap I → Prop) :
    (∃ u, q u) ↔ q none ∨ q (some none) ∨ ∃ i, q (some (some i)) := by
  constructor
  · rintro ⟨(_ | (_ | i)), h⟩ <;> aesop
  · rintro (h | h | ⟨i,h⟩) <;> exact ⟨_,h⟩

theorem oriented {I : Type} {r : I → I → Prop} (hr : IsOriented r) :
    IsOriented (edge r) := by
  constructor
  · rintro (_ | (_ | i)) <;> simp [edge, hr.loopless]
  · rintro (_ | (_ | i)) (_ | (_ | j)) <;> simp [edge] <;> exact hr.asymmetric

theorem memSec {I : Type} [Fintype I] [Nonempty I] (r : I → I → Prop)
    (u v : Wrap I) : v ∈ secondNeighbors (edge r) u ↔ sec r u v := by
  classical
  rcases u with _ | (_ | i) <;> rcases v with _ | (_ | j) <;>
    simp [sec, secondNeighbors, existsWrap, edge]

noncomputable def col {I : Type} [Fintype I] (r : I → I → Prop)
    (y : I → ℤ) (j : I) := ∑ i, y i * signedNeighbor r i j

theorem colScale {I : Type} [Fintype I] (r : I → I → Prop)
    (c : ℤ) (w : I → ℤ) (j : I) :
    col r (fun i => c * w i) j = c * col r w j := by
  simp only [col, Finset.mul_sum, mul_assoc]

theorem colWrap {I : Type} [Fintype I] [Nonempty I] (r : I → I → Prop)
    (y : Wrap I → ℤ) (v : Wrap I) :
    col (edge r) y v =
    match v with
    | none => y (some none) - ∑ i : I, y (some (some i))
    | some none => (∑ i : I, y (some (some i))) - y none
    | some (some j) => y none - y (some none) + col r (fun i => y (some (some i))) j := by
  classical
  rcases v with _ | (_ | j) <;>
    simp [col, Fintype.sum_option, signedNeighbor, firstNeighbors, memSec,
      edge, sec, mul_sub, Finset.sum_sub_distrib, mul_ite] <;> ring

def lift {I : Type} [Fintype I] (w : I → ℤ) : Wrap I → ℤ
  | none => ∑ i, w i
  | some none => ∑ i, w i
  | some (some i) => w i

def flow {I : Type} [Fintype I] (w : I → ℤ) : Wrap I → Wrap I → ℤ
  | none, some (some i) => w i
  | some (some i), some none => w i
  | some none, none => ∑ i, w i
  | _, _ => 0

theorem flow_margins {I : Type} [Fintype I] (w : I → ℤ) (u : Wrap I) :
    (∑ v, flow w u v) = lift w u ∧ (∑ v, flow w v u) = lift w u := by
  rcases u with _ | (_ | i) <;> simp [Fintype.sum_option, flow, lift]

theorem flow_supported {I : Type} [Fintype I] (w : I → ℤ) (r : I → I → Prop)
    (u v : Wrap I) (h : ¬ edge r u v) : flow w u v = 0 := by
  rcases u with _ | (_ | i) <;> rcases v with _ | (_ | j) <;>
    simp_all [edge, flow]

def Family (k : ℕ) {I : Type} [Fintype I] (s : I) (r : I → I → Prop)
    (w : I → ℤ) : Prop :=
  IsOriented r ∧ Fintype.card I = 2*k+1 ∧ (∑ i, w i) = (3 : ℤ)^k ∧
  w s = 1 ∧ (∀ i, 0 < w i) ∧ (∀ j, col r w j = 0) ∧
  ∀ y : I → ℤ, (∀ j, col r y j ≤ 0) → ∀ i, y i = y s * w i

theorem family_succ {k : ℕ} {I : Type} [Fintype I] {s : I}
    {r : I → I → Prop} {w : I → ℤ} (h : Family k s r w) :
    Family (k+1) (some (some s)) (edge r) (lift w) := by
  classical
  letI : Nonempty I := ⟨s⟩
  obtain ⟨hr, hn, hm, hu, hp, hz, hrig⟩ := h
  refine ⟨oriented hr, ?_, ?_, hu, ?_, ?_, ?_⟩
  · simp [Fintype.card_option, hn] <;> omega
  · simp [Fintype.sum_option, lift, hm, pow_succ] <;> ring
  · rintro (_ | (_ | i))
    · change 0 < ∑ j, w j
      rw [hm]
      positivity
    · change 0 < ∑ j, w j
      rw [hm]
      positivity
    · exact hp i
  · intro j
    rw [colWrap]
    rcases j with _ | (_ | i) <;> simp [lift, hz]
  · intro y hd
    let t : I → ℤ := fun i => y (some (some i))
    have ha := hd none
    have hb := hd (some none)
    rw [colWrap] at ha hb
    change y (some none) - (∑ i, t i) ≤ 0 at ha
    change (∑ i, t i) - y none ≤ 0 at hb
    have inner (j : I) : y none - y (some none) + col r t j ≤ 0 := by
      have hh := hd (some (some j))
      rw [colWrap] at hh
      exact hh
    have low (j : I) : col r t j ≤ 0 := by
      have := inner j
      omega
    let c := t s
    have he (i : I) : t i = c * w i := hrig t low i
    have z : col r t s = 0 := by
      calc
        _ = col r (fun i => c * w i) s :=
          congrArg (fun u => col r u s) (funext he)
        _ = c * col r w s := colScale r c w s
        _ = 0 := by rw [hz s, mul_zero]
    have hh := inner s
    rw [z, add_zero] at hh
    have ht : (∑ i, t i) = c * ∑ i, w i := by
      simp only [he, Finset.mul_sum]
    rintro (_ | (_ | i))
    · change y none = c * ∑ i, w i
      omega
    · change y (some none) = c * ∑ i, w i
      omega
    · exact he i

theorem exponential_dual (k : ℕ) :
    ∃ (I : Type) (fin : Fintype I) (s : I) (r : I → I → Prop) (w : I → ℤ),
      @Family k I fin s r w := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, (), fun _ _ => False, fun _ => 1, ?_⟩
    refine ⟨⟨fun _ h => h, fun {_ _} h => False.elim h⟩, by decide, by simp,
      rfl, fun _ => by decide, ?_, ?_⟩
    · intro j
      simp [col, signedNeighbor, firstNeighbors, secondNeighbors]
    · intro y _ i
      cases i
      simp
  | succ k ih =>
    obtain ⟨I, fin, s, r, w, h⟩ := ih
    letI : Fintype I := fin
    exact ⟨Wrap I, inferInstance, some (some s), edge r, lift w, family_succ h⟩

end NestedTriangles



end Problem
