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

namespace PrivateDeletion
open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

theorem pairing (M B : Matrix V V ℚ) (hMB : M * B = 1) (hBM : B * M = 1)
    (d : V) (x y : V → ℚ) (hx : x d = 0) (hy : y d = 0) (a b : ℚ) :
    (Pi.single d a - y ᵥ* M) ⬝ᵥ (B *ᵥ (Pi.single d b - M *ᵥ x)) =
      a * b * B d d + y ⬝ᵥ (M *ᵥ x) := by
  have he : (B *ᵥ Pi.single d b) d = B d d * b := dotProduct_single (B d) b d
  rw [mulVec_sub, mulVec_mulVec, hBM, one_mulVec, sub_dotProduct,
    dotProduct_sub, dotProduct_sub, single_dotProduct, he, single_dotProduct,
    dotProduct_mulVec (y ᵥ* M) B _, vecMul_vecMul, hMB, vecMul_one,
    dotProduct_single, hx, hy, dotProduct_mulVec y M x]
  ring

theorem col_nonneg (A : Matrix V V ℚ) (hA : ∀ i j, 0 ≤ A i j)
    (v : V → ℚ) (hv : ∀ j, 0 ≤ v j) (i : V) : 0 ≤ (A *ᵥ v) i :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (hA i j) (hv j))

theorem row_nonneg (A : Matrix V V ℚ) (hA : ∀ i j, 0 ≤ A i j)
    (v : V → ℚ) (hv : ∀ j, 0 ≤ v j) (i : V) : 0 ≤ (v ᵥ* A) i :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (hv j) (hA j i))

theorem private_bound (M B L : Matrix V V ℚ)
    (hMB : M * B = 1) (hBM : B * M = 1)
    (hB : ∀ i j, 0 ≤ B i j) (hL : ∀ i j, 0 ≤ L i j)
    (d : V) (x y : V → ℚ) (hxd : x d = 0) (hyd : y d = 0)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hNx : ∀ i, i ≠ d → ((M + L) *ᵥ x) i ≤ 0)
    (hyN : ∀ j, j ≠ d → (y ᵥ* (M + L)) j ≤ 0) :
    y ⬝ᵥ (L *ᵥ x) ≤ (y ᵥ* M) d * (M *ᵥ x) d * B d d := by
  let a := (y ᵥ* M) d
  let b := (M *ᵥ x) d
  let p := Pi.single d a - y ᵥ* M
  let q := Pi.single d b - M *ᵥ x
  have hp (i : V) : 0 ≤ p i := by
    by_cases h : i = d
    · subst i; simp [p, a]
    · have hn := hyN i h
      rw [vecMul_add] at hn
      change (y ᵥ* M) i + (y ᵥ* L) i ≤ 0 at hn
      have hm : (y ᵥ* M) i ≤ 0 := by linarith [row_nonneg L hL y hy i]
      simpa [p, Pi.single_apply, h, Ne.symm h] using hm
  have hq (i : V) : 0 ≤ q i := by
    by_cases h : i = d
    · subst i; simp [q, b]
    · have hn := hNx i h
      rw [add_mulVec] at hn
      change (M *ᵥ x) i + (L *ᵥ x) i ≤ 0 at hn
      have hm : (M *ᵥ x) i ≤ 0 := by linarith [col_nonneg L hL x hx i]
      simpa [q, Pi.single_apply, h, Ne.symm h] using hm
  have hprod : 0 ≤ p ⬝ᵥ (B *ᵥ q) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (col_nonneg B hB q hq i))
  have hid : p ⬝ᵥ (B *ᵥ q) = a * b * B d d + y ⬝ᵥ (M *ᵥ x) :=
    pairing M B hMB hBM d x y hxd hyd a b
  have hdual : y ⬝ᵥ ((M + L) *ᵥ x) ≤ 0 := by
    change (∑ i, y i * ((M + L) *ᵥ x) i) ≤ 0
    apply Finset.sum_nonpos
    intro i _
    by_cases h : i = d
    · simp [h, hyd]
    · exact mul_nonpos_of_nonneg_of_nonpos (hy i) (hNx i h)
  rw [add_mulVec, dotProduct_add] at hdual
  change _ ≤ a * b * B d d
  linarith

end PrivateDeletion



end Problem
