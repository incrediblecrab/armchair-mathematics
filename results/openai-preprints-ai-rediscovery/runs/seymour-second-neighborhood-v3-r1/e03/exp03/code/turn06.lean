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

namespace RingArms
open _root_.Problem.Problem

abbrev Vtx (I : Type) := Option (Option I)

def E {I : Type} (p : I → I) : Vtx I → Vtx I → Prop
  | none, some (some _) => True
  | some (some _), some none => True
  | some none, none => True
  | some (some i), some (some j) => i = p j
  | _, _ => False

def S {I : Type} (p : I → I) : Vtx I → Vtx I → Prop
  | none, some none => True
  | some none, some (some _) => True
  | some (some _), none => True
  | some (some i), some (some j) => i = p (p j)
  | _, _ => False

private theorem existsV {I : Type} (q : Vtx I → Prop) :
    (∃ u, q u) ↔ q none ∨ q (some none) ∨ ∃ i, q (some (some i)) := by
  constructor
  · rintro ⟨(_ | (_ | i)), h⟩ <;> aesop
  · rintro (h | h | ⟨i,h⟩) <;> exact ⟨_,h⟩

theorem oriented {I : Type} (p : I → I)
    (h₁ : ∀ i, p i ≠ i) (h₂ : ∀ i, p (p i) ≠ i) : IsOriented (E p) := by
  constructor
  · rintro (_ | (_ | i)) <;> simp [E] <;> grind
  · rintro (_ | (_ | i)) (_ | (_ | j)) <;> simp [E] <;> grind

theorem memS {I : Type} [Fintype I] [Nonempty I] (p : I → I)
    (h₁ : ∀ i, p i ≠ i) (h₂ : ∀ i, p (p i) ≠ i) (u v : Vtx I) :
    v ∈ secondNeighbors (E p) u ↔ S p u v := by
  classical
  rcases u with _ | (_ | i) <;> rcases v with _ | (_ | j) <;>
    simp [secondNeighbors, existsV, E, S] <;> grind

theorem colForm {I : Type} [Fintype I] [Nonempty I] (p : I → I)
    (h₁ : ∀ i, p i ≠ i) (h₂ : ∀ i, p (p i) ≠ i) (y : Vtx I → ℤ)
    (v : Vtx I) :
    (∑ u, y u * signedNeighbor (E p) u v) =
    match v with
    | none => y (some none) - ∑ i : I, y (some (some i))
    | some none => (∑ i : I, y (some (some i))) - y none
    | some (some j) => y none - y (some none) +
        y (some (some (p j))) - y (some (some (p (p j)))) := by
  classical
  rcases v with _ | (_ | j) <;>
    simp [Fintype.sum_option, signedNeighbor, firstNeighbors, memS p h₁ h₂,
      E, S, mul_sub, Finset.sum_sub_distrib, mul_ite] <;> ring

def profile {I : Type} [Fintype I] (c : ℤ) : Vtx I → ℤ
  | none => (Fintype.card I : ℤ) * c
  | some none => (Fintype.card I : ℤ) * c
  | some (some _) => c

theorem blowup_good {I W : Type} [Fintype I] [Nonempty I] [Fintype W]
    (p : I → I) (h₁ : ∀ i, p i ≠ i) (h₂ : ∀ i, p (p i) ≠ i)
    {q : W → Vtx I} (hq : Function.Surjective q) :
    ∃ a : W,
      (firstNeighbors (fun u v => E p (q u) (q v)) a).card ≤
      (secondNeighbors (fun u v => E p (q u) (q v)) a).card := by
  classical
  apply good_of_blowup_dual (oriented p h₁ h₂) hq (profile 1)
  · rintro (_ | (_ | i)) <;> simp [profile]
  · exact ⟨some (some (Classical.choice ‹Nonempty I›)), by simp [profile]⟩
  · intro j
    rw [colForm p h₁ h₂]
    rcases j with _ | (_ | i) <;> simp [profile]

theorem dual_iff {I : Type} [Fintype I] [Nonempty I] (p : Equiv.Perm I)
    (h₁ : ∀ i, p i ≠ i) (h₂ : ∀ i, p (p i) ≠ i)
    (orbit : ∀ i j : I, ∃ n : ℕ, ((p : I → I)^[n]) i = j)
    (y : Vtx I → ℤ) :
    (∀ v, (∑ u, y u * signedNeighbor (E p) u v) ≤ 0) ↔
      ∃ c : ℤ, y = profile c := by
  classical
  constructor
  · intro hd
    have ha := hd none
    have hb := hd (some none)
    rw [colForm p h₁ h₂] at ha hb
    change y (some none) - (∑ i : I, y (some (some i))) ≤ 0 at ha
    change (∑ i : I, y (some (some i))) - y none ≤ 0 at hb
    have step (i : I) : y (some (some i)) ≤ y (some (some (p i))) := by
      obtain ⟨j, rfl⟩ := p.surjective i
      have h := hd (some (some j))
      rw [colForm p h₁ h₂] at h
      change y none - y (some none) + y (some (some (p j))) -
        y (some (some (p (p j)))) ≤ 0 at h
      omega
    have walk (i : I) (n : ℕ) :
        y (some (some i)) ≤ y (some (some (((p : I → I)^[n]) i))) := by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (step _)
    have between (i j : I) : y (some (some i)) ≤ y (some (some j)) := by
      obtain ⟨n, hn⟩ := orbit i j
      simpa only [hn] using walk i n
    let s : I := Classical.choice ‹Nonempty I›
    let c := y (some (some s))
    have hc (i : I) : y (some (some i)) = c :=
      le_antisymm (between i s) (between s i)
    have hs : (∑ i : I, y (some (some i))) = (Fintype.card I : ℤ) * c := by
      simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hx := hd (some (some s))
    rw [colForm p h₁ h₂] at hx
    change y none - y (some none) + y (some (some (p s))) -
      y (some (some (p (p s)))) ≤ 0 at hx
    simp only [hc] at hx
    refine ⟨c, funext ?_⟩
    rintro (_ | (_ | i))
    · change y none = (Fintype.card I : ℤ) * c
      omega
    · change y (some none) = (Fintype.card I : ℤ) * c
      omega
    · exact hc i
  · rintro ⟨c, rfl⟩ v
    rw [colForm p h₁ h₂]
    rcases v with _ | (_ | j) <;> simp [profile]

-- `along i` is the mass on the internal arc p i → i.
structure Mass (I : Type) where
  enter : I → ℤ
  leave : I → ℤ
  back : ℤ
  along : I → ℤ

def NonnegMass {I : Type} (f : Mass I) : Prop :=
  (∀ i, 0 ≤ f.enter i) ∧ (∀ i, 0 ≤ f.leave i) ∧ 0 ≤ f.back ∧
  (∀ i, 0 ≤ f.along i)

def Carries {I : Type} [Fintype I] (p : Equiv.Perm I) (f : Mass I)
    (y : Vtx I → ℤ) : Prop :=
  (∑ i, f.enter i) = y none ∧ f.back = y none ∧
  (∑ i, f.leave i) = y (some none) ∧ f.back = y (some none) ∧
  (∀ i, f.enter i + f.along i = y (some (some i))) ∧
  (∀ i, f.leave i + f.along (p.symm i) = y (some (some i)))

def triangleMass {I : Type} [Fintype I] (c : ℤ) : Mass I :=
  ⟨fun _ => c, fun _ => c, (Fintype.card I : ℤ) * c, fun _ => 0⟩

theorem circulation_iff {I : Type} [Fintype I] [Nonempty I] (p : Equiv.Perm I)
    (h₁ : ∀ i, p i ≠ i) (h₂ : ∀ i, p (p i) ≠ i)
    (orbit : ∀ i j : I, ∃ n : ℕ, ((p : I → I)^[n]) i = j)
    (f : Mass I) (y : Vtx I → ℤ) :
    (NonnegMass f ∧ Carries p f y ∧
      ∀ v, (∑ u, y u * signedNeighbor (E p) u v) ≤ 0) ↔
    ∃ c : ℤ, 0 ≤ c ∧ y = profile c ∧ f = triangleMass c := by
  classical
  constructor
  · rintro ⟨⟨hne, _, _, hna⟩, ⟨hstart, hback, _, _, hin, hout⟩, hy⟩
    obtain ⟨c, rfl⟩ := (dual_iff p h₁ h₂ orbit y).mp hy
    change (∑ i, f.enter i) = (Fintype.card I : ℤ) * c at hstart
    change f.back = (Fintype.card I : ℤ) * c at hback
    change ∀ i, f.enter i + f.along i = c at hin
    change ∀ i, f.leave i + f.along (p.symm i) = c at hout
    have hsum : (∑ i, f.enter i) + (∑ i, f.along i) = (Fintype.card I : ℤ) * c := by
      calc
        _ = ∑ i, (f.enter i + f.along i) := Finset.sum_add_distrib.symm
        _ = ∑ _i : I, c := Finset.sum_congr rfl fun i _ => hin i
        _ = _ := by simp
    have hz (i : I) : f.along i = 0 := by
      have hle : f.along i ≤ ∑ j, f.along j :=
        Finset.single_le_sum (fun j _ => hna j) (Finset.mem_univ i)
      have := hna i
      omega
    have he (i : I) : f.enter i = c := by simpa only [hz, add_zero] using hin i
    have hl (i : I) : f.leave i = c := by simpa only [hz, add_zero] using hout i
    let i := Classical.choice ‹Nonempty I›
    refine ⟨c, (hne i).trans_eq (he i), rfl, ?_⟩
    calc
      f = ⟨f.enter, f.leave, f.back, f.along⟩ := rfl
      _ = triangleMass c := by simp only [triangleMass, funext he, funext hl, hback, funext hz]
  · rintro ⟨c, hc, rfl, rfl⟩
    refine ⟨?_, ?_, (dual_iff p h₁ h₂ orbit _).mpr ⟨c, rfl⟩⟩
    · refine ⟨fun _ => hc, fun _ => hc, ?_, fun _ => le_rfl⟩
      change 0 ≤ (Fintype.card I : ℤ) * c
      positivity
    · simp [Carries, triangleMass, profile]

end RingArms



end Problem
