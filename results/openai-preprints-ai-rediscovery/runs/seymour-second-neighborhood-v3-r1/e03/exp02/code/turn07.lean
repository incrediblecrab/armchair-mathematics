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

namespace DeletionAlternative

open _root_.Problem.Problem

variable {V : Type} [Fintype V]

def act (A : V → V → ℚ) (x : V → ℚ) (i : V) : ℚ :=
  ∑ j, A i j * x j

def op (A : V → V → ℚ) : (V → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun := act A
  map_add' x y := by
    funext i
    simp [act, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    change (∑ j, A i j * (c * x j)) = c * ∑ j, A i j * x j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem strict_coordinates (R : V → V → ℚ)
    (off : ∀ i j, i ≠ j → R i j ≤ 0) (w : V → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 < act R w i) : ∀ i, 0 < w i := by
  intro i
  by_contra! hn
  have hz := le_antisymm hn (hw i)
  have h : act R w i ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    by_cases e : i = j
    · subst j
      simp [hz]
    · exact mul_nonpos_of_nonpos_of_nonneg (off i j e) (hw j)
  exact (not_lt_of_ge h) (hs i)

variable [Nonempty V]

theorem minimum_principle (R : V → V → ℚ)
    (off : ∀ i j, i ≠ j → R i j ≤ 0) (w : V → ℚ)
    (hw : ∀ i, 0 < w i) (hs : ∀ i, 0 < act R w i)
    (x : V → ℚ) (hx : ∀ i, 0 ≤ act R x i) : ∀ i, 0 ≤ x i := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset V)
    (fun i => x i / w i) Finset.univ_nonempty
  let c := x k / w k
  have hle (j : V) : c * w j ≤ x j :=
    (le_div_iff₀ (hw j)).mp (hk j (Finset.mem_univ _))
  have he : c * w k = x k := div_mul_cancel₀ _ (hw k).ne'
  have hb : act R x k ≤ c * act R w k := by
    unfold act
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : k = j
    · subst j
      calc
        R k k * x k = R k k * (c * w k) := congrArg (R k k * ·) he.symm
        _ = _ := by ring
    · calc
        R k j * x j ≤ R k j * (c * w j) :=
          mul_le_mul_of_nonpos_left (hle j) (off k j h)
        _ = _ := by ring
  have hc : 0 ≤ c := by
    by_contra! h
    exact (not_lt_of_ge ((hx k).trans hb)) (mul_neg_of_neg_of_pos h (hs k))
  exact fun j => (mul_nonneg hc (hw j).le).trans (hle j)

theorem separator_gap (M Y R : V → V → ℚ)
    (hR : ∀ d j, R d j = ∑ i, Y d i * M i j)
    (hy : ∀ d i, 0 ≤ Y d i) (hmass : ∀ d, ∃ i, 0 < Y d i)
    (off : ∀ d j, d ≠ j → R d j ≤ 0)
    (w : V → ℚ) (hw : ∀ i, 0 ≤ w i) (hs : ∀ d, 0 < act R w d) :
    ∃ x : V → ℚ, (∀ i, 0 < x i) ∧ ∀ i, act M x i = 1 := by
  classical
  have hwp := strict_coordinates R off w hw hs
  have comp (x : V → ℚ) (d : V) : act R x d = act Y (act M x) d := by
    unfold act
    simp_rw [hR, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  let L := op M
  have kn {z : V → ℚ} (hz : L z = 0) : ∀ i, 0 ≤ z i := by
    apply minimum_principle R off w hwp hs
    intro i
    change act M z = 0 at hz
    rw [comp, hz]
    simp [act]
  have inj : Function.Injective L := by
    intro a b hab
    have h₁ : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have h₂ : L (b - a) = 0 := by rw [map_sub, hab, sub_self]
    funext i
    have p := kn h₁ i
    have q := kn h₂ i
    change 0 ≤ a i - b i at p
    change 0 ≤ b i - a i at q
    linarith
  have surj : Function.Surjective L := by
    first
    | exact (LinearMap.injective_iff_surjective L).mp inj
    | exact (FiniteDimensional.injective_iff_surjective L).mp inj
    | exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl L).mp inj
    | exact?
  obtain ⟨x, hx⟩ := surj (fun _ => 1)
  change act M x = (fun _ => 1) at hx
  have hRx (i : V) : 0 < act R x i := by
    rw [comp, hx]
    obtain ⟨j, hj⟩ := hmass i
    simpa [act] using
      (Finset.sum_pos' (s := (Finset.univ : Finset V)) (fun k _ => hy i k)
        ⟨j, Finset.mem_univ _, hj⟩)
  have hxn := minimum_principle R off w hwp hs x (fun i => (hRx i).le)
  exact ⟨x, strict_coordinates R off x hxn hRx, fun i => congrFun hx i⟩

theorem clear_positive (x : V → ℚ) (hx : ∀ i, 0 < x i) :
    ∃ (L : ℕ) (u : V → ℕ), 0 < L ∧ (∀ i, 0 < u i) ∧
      ∀ i, (u i : ℚ) = (L : ℚ) * x i := by
  classical
  let L := ∏ i, (x i).den
  have hL : 0 < L := Finset.prod_pos (fun i _ => (x i).den_pos)
  have single (i : V) : ∃ u : ℕ, (u : ℚ) = (L : ℚ) * x i := by
    have hd : (x i).den ∣ L :=
      Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hd
    have eqn : x i * ((x i).den : ℚ) = ((x i).num : ℚ) := by
      first
      | exact Rat.mul_den_eq_num _
      | exact (eq_div_iff (by exact_mod_cast (x i).den_pos.ne')).mp
          (Rat.num_div_den _).symm
      | exact?
    have npos : (0 : ℚ) < ((x i).num : ℚ) := by
      rw [← eqn]
      exact mul_pos (hx i) (by exact_mod_cast (x i).den_pos)
    have hn : (0 : ℤ) ≤ (x i).num := by exact_mod_cast npos.le
    have en : ((x i).num.toNat : ℚ) = ((x i).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hn
    refine ⟨k * (x i).num.toNat, ?_⟩
    rw [Nat.cast_mul, en, hk, Nat.cast_mul, ← eqn]
    ring
  choose u hu using single
  refine ⟨L, u, hL, fun i => ?_, hu⟩
  have h : (0 : ℚ) < (u i : ℚ) := by
    rw [hu]
    exact mul_pos (by exact_mod_cast hL) (hx i)
  exact_mod_cast h

theorem graph_action (r : V → V → Prop) (x : V → ℚ) (i : V) :
    act (fun a b => (signedNeighbor r a b : ℚ)) x i =
      (firstNeighbors r i).sum x - (secondNeighbors r i).sum x := by
  classical
  have he (j : V) : (signedNeighbor r i j : ℚ) * x j =
      (if j ∈ firstNeighbors r i then x j else 0) -
      (if j ∈ secondNeighbors r i then x j else 0) := by
    by_cases hf : j ∈ firstNeighbors r i <;>
      by_cases hs : j ∈ secondNeighbors r i <;> simp [signedNeighbor, hf, hs]
  have filt (s : Finset V) : Finset.univ.filter (fun j => j ∈ s) = s := by
    ext j
    simp
  simp only [act, he, Finset.sum_sub_distrib, ← Finset.sum_filter, filt]

theorem notP_of_deletion_separator (r : V → V → Prop) (hr : IsOriented r)
    (Y R : V → V → ℚ)
    (hR : ∀ d j, R d j = ∑ i, Y d i * (signedNeighbor r i j : ℚ))
    (hy : ∀ d i, 0 ≤ Y d i) (hmass : ∀ d, ∃ i, 0 < Y d i)
    (off : ∀ d j, d ≠ j → R d j ≤ 0)
    (w : V → ℚ) (hw : ∀ i, 0 ≤ w i) (hs : ∀ d, 0 < act R w d) : ¬ P := by
  classical
  obtain ⟨x, hx, hMx⟩ := separator_gap _ Y R hR hy hmass off w hw hs
  obtain ⟨L, u, hL, hu, he⟩ := clear_positive x hx
  apply notP_of_weighted_gap hr u hu
  intro i
  have hi := hMx i
  rw [graph_action] at hi
  have hg : (secondNeighbors r i).sum x < (firstNeighbors r i).sum x := by
    linarith
  have hsum (s : Finset V) : ((s.sum u : ℕ) : ℚ) = (L : ℚ) * s.sum x := by
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact he j
  have hh : (((secondNeighbors r i).sum u : ℕ) : ℚ) <
      (((firstNeighbors r i).sum u : ℕ) : ℚ) := by
    rw [hsum, hsum]
    exact mul_lt_mul_of_pos_left hg (by exact_mod_cast hL)
  exact_mod_cast hh

end DeletionAlternative



end Problem
