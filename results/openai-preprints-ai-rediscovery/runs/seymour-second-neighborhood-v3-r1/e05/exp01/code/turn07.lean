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

namespace PrivateCut

noncomputable def cover {V : Type} [Fintype V] (r : V → V → Prop) (s : Finset V) :
    Finset V := by
  classical
  exact s ∪ s.biUnion (firstNeighbors r)

noncomputable def lost {V : Type} [Fintype V] (r : V → V → Prop) (i d : V) :
    Finset V := by
  classical
  exact cover r (firstNeighbors r i) \ cover r ((firstNeighbors r i).erase d)

noncomputable def priv {V : Type} [Fintype V] (r : V → V → Prop) (i d : V) :
    Finset V := by
  classical
  exact (lost r i d).erase d

theorem priv_subset {V : Type} [Fintype V] (r : V → V → Prop) (i d : V) :
    priv r i d ⊆ lost r i d := by
  classical
  exact Finset.erase_subset _ _

theorem mem_priv {V : Type} [Fintype V] (r : V → V → Prop) (i d j : V)
    (hid : r i d) :
    j ∈ priv r i d ↔
      j ≠ d ∧ ¬ r i j ∧ r d j ∧ ∀ t, r i t → r t j → t = d := by
  classical
  simp only [priv, lost, cover, firstNeighbors, Finset.mem_erase, Finset.mem_sdiff,
    Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  grind

theorem card_budget {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (B : V → V → ℚ) (hB : ∀ j k, 0 ≤ B j k)
    (cut : ∀ v u, r v u → ∀ k,
      (if v = k then (1 : ℚ) else 0) + ∑ j ∈ lost r v u, B j k ≤ 2 * B u k)
    (i d : V) (hid : r i d) :
    ((priv r i d).card : ℚ) ≤ 4 * B d d := by
  have hedge (j : V) (hj : j ∈ priv r i d) : 1 ≤ 2 * B j d := by
    have hdj := ((mem_priv r i d j hid).mp hj).2.2.1
    have hh : 1 + ∑ t ∈ lost r d j, B t d ≤ 2 * B j d := by
      simpa using cut d j hdj d
    linarith [Finset.sum_nonneg (s := lost r d j) (fun t _ => hB t d)]
  have hs : ∑ j ∈ priv r i d, B j d ≤ ∑ j ∈ lost r i d, B j d :=
    Finset.sum_le_sum_of_subset_of_nonneg (priv_subset r i d) (fun j _ _ => hB j d)
  have hc := cut i d hid d
  have hn : (0 : ℚ) ≤ (if i = d then 1 else 0) := by split <;> norm_num
  calc
    ((priv r i d).card : ℚ) = ∑ _j ∈ priv r i d, (1 : ℚ) := by simp
    _ ≤ ∑ j ∈ priv r i d, 2 * B j d := Finset.sum_le_sum hedge
    _ = 2 * ∑ j ∈ priv r i d, B j d := (Finset.mul_sum ..).symm
    _ ≤ 4 * B d d := by linarith

theorem second_survives {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (d : V) (hp : ∀ i, r i d → priv r i d = ∅)
    (i j : {t : V // t ≠ d}) :
    j ∈ secondNeighbors (fun a b : {t : V // t ≠ d} => r a.val b.val) i ↔
      j.val ∈ secondNeighbors r i.val := by
  classical
  simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, hn, t, hit, htj⟩
    exact ⟨fun h => hne (Subtype.ext h), hn, t.val, hit, htj⟩
  · rintro ⟨hne, hn, u, hiu, huj⟩
    refine ⟨fun he => hne (congrArg Subtype.val he), hn, ?_⟩
    by_cases h : u = d
    · subst u
      by_contra hno
      have huniq (t : V) (hit : r i.val t) (htj : r t j.val) : t = d := by
        by_contra htd
        exact hno ⟨⟨t, htd⟩, hit, htj⟩
      have hm := (mem_priv r i.val d j.val hiu).mpr ⟨j.property, hn, huj, huniq⟩
      simpa [hp i.val hiu] using hm
    · exact ⟨⟨u, h⟩, hiu, huj⟩

end PrivateCut

namespace PrivateCofactor
open Matrix

theorem principal_cofactor {n : ℕ} (M B : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hMB : M * B = 1) :
    (M.submatrix Fin.succ Fin.succ).det = M.det * B 0 0 := by
  have hadj : M.adjugate = M.det • B := calc
    M.adjugate = M.adjugate * (M * B) := by rw [hMB, mul_one]
    _ = (M.adjugate * M) * B := (mul_assoc ..).symm
    _ = M.det • B := by rw [Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  let T := M.updateRow 0 (Pi.single (0 : Fin (n+1)) (1 : ℚ))
  have hs : T.submatrix Fin.succ (0 : Fin (n+1)).succAbove =
      M.submatrix Fin.succ Fin.succ := by
    ext i j
    simp [T, Matrix.submatrix, Matrix.updateRow, Function.update, Fin.zero_succAbove]
  have hc : M.adjugate 0 0 = (M.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.adjugate_apply]
    change T.det = _
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n+1))]
    · rw [hs]
      simp [T, Matrix.updateRow, Function.update]
    · intro j _ hj
      simp [T, Matrix.updateRow, Function.update, Pi.single_apply, hj, Ne.symm hj]
    · simp
  rw [← hc, hadj]
  rfl

theorem zero_diag_of_singular {n : ℕ} (M B : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hMB : M * B = 1) (hs : (M.submatrix Fin.succ Fin.succ).det = 0) :
    B 0 0 = 0 := by
  have hd := congrArg Matrix.det hMB
  rw [Matrix.det_mul, Matrix.det_one] at hd
  have hn : M.det ≠ 0 := by intro h; simp [h] at hd
  rw [principal_cofactor M B hMB] at hs
  exact (mul_eq_zero.mp hs).resolve_left hn

theorem singular_deletion_preserves_seconds {n : ℕ}
    (M B : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (r : Fin (n+1) → Fin (n+1) → Prop)
    (hMB : M * B = 1) (hs : (M.submatrix Fin.succ Fin.succ).det = 0)
    (hB : ∀ j k, 0 ≤ B j k)
    (cut : ∀ v u, r v u → ∀ k,
      (if v = k then (1 : ℚ) else 0) + ∑ j ∈ PrivateCut.lost r v u, B j k ≤ 2 * B u k)
    (i j : {t : Fin (n+1) // t ≠ 0}) :
    j ∈ secondNeighbors (fun a b : {t : Fin (n+1) // t ≠ 0} => r a.val b.val) i ↔
      j.val ∈ secondNeighbors r i.val := by
  have hz := zero_diag_of_singular M B hMB hs
  refine PrivateCut.second_survives r 0 ?_ i j
  intro t ht
  apply Finset.card_eq_zero.mp
  have hh := PrivateCut.card_budget r (fun j k => B j k) hB cut t 0 ht
  rw [hz, mul_zero] at hh
  exact_mod_cast (le_antisymm hh (by positivity))

end PrivateCofactor



end Problem
