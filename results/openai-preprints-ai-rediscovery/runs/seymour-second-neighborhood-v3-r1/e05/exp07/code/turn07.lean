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

namespace DeletionPartner

variable {V : Type} [Fintype V]

noncomputable def mass (E : V → V → Prop) (f : V → V → ℚ) : ℚ := by
  classical
  exact ∑ i, ∑ j, if E i j then f i j else 0

-- Use up to u of each private cost against outgoing flow. The unspent
-- part of the very same cost is still available against incoming flow.
theorem residual_bound (E : V → V → Prop) {f : V → V → ℚ} {y : V → ℚ}
    (hf : ∀ i j, 0 ≤ f i j) (hout : ∀ i, ∑ j, f i j = y i)
    (hin : ∀ j, ∑ i, f i j = y j) {u : ℚ} (hu : 0 ≤ u)
    (p : V → ℚ) (hp : ∀ i, 0 ≤ p i) :
    u * mass E f - (∑ i, y i * p i) ≤
      mass E (fun i j => f i j * max (u - min u (p i) - (p j - min u (p j))) 0) := by
  classical
  let a (i : V) := min u (p i)
  let b (i : V) := p i - a i
  let c (i j : V) := max (u - a i - b j) 0
  change _ ≤ mass E (fun i j => f i j * c i j)
  have ha (i : V) : 0 ≤ a i := le_min hu (hp i)
  have hb (i : V) : 0 ≤ b i := sub_nonneg.mpr (min_le_right _ _)
  have h₁ : (∑ i, ∑ j, f i j * a i) = ∑ i, y i * a i := by
    simp_rw [← Finset.sum_mul, hout]
  have h₂ : (∑ i, ∑ j, f i j * b j) = ∑ j, y j * b j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hin]
  have hcost : (∑ i, ∑ j, f i j * (a i + b j)) = ∑ i, y i * p i := by
    calc
      _ = (∑ i, ∑ j, f i j * a i) + ∑ i, ∑ j, f i j * b j := by
        simp only [mul_add, Finset.sum_add_distrib]
      _ = _ := by
        rw [h₁, h₂, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [b]
        ring
  apply sub_le_iff_le_add.mpr
  rw [← hcost]
  unfold mass
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  by_cases h : E i j
  · simp only [if_pos h]
    have hle : u - a i - b j ≤ c i j := le_max_left _ _
    have hd : u ≤ c i j + (a i + b j) := by linarith
    calc
      u * f i j = f i j * u := mul_comm _ _
      _ ≤ f i j * (c i j + (a i + b j)) := mul_le_mul_of_nonneg_left hd (hf i j)
      _ = _ := by ring
  · simp only [if_neg h, mul_zero, zero_add]
    exact mul_nonneg (hf i j) (add_nonneg (ha i) (hb j))

theorem clean_to_light (E : V → V → Prop) {f : V → V → ℚ} {y w : V → ℚ}
    (hf : ∀ i j, 0 ≤ f i j) (hout : ∀ i, ∑ j, f i j = y i)
    (hin : ∀ j, ∑ i, f i j = y j) (d : V) (K : V → Finset V)
    (hw : ∀ j, 0 ≤ w j) (hmin : ∀ j, w d ≤ w j)
    (hgap : (∑ i, y i * (K i).sum w) < w d * mass E f) :
    ∃ i k, E i k ∧ 0 < f i k ∧ K i = ∅ ∧
      (K k).sum w < 2 * w d ∧ (K k).card ≤ 1 := by
  classical
  let p (i : V) := (K i).sum w
  have hp (i : V) : 0 ≤ p i := Finset.sum_nonneg (fun j _ => hw j)
  let g (i j : V) :=
    f i j * max (w d - min (w d) (p i) - (p j - min (w d) (p j))) 0
  have hpos : 0 < mass E g :=
    (sub_pos.mpr hgap).trans_le (residual_bound E hf hout hin (hw d) p hp)
  have hex : ∃ i j, E i j ∧ 0 < g i j := by
    by_contra! h
    have hh : mass E g ≤ 0 := by
      unfold mass
      refine Finset.sum_nonpos (fun i _ => Finset.sum_nonpos (fun j _ => ?_))
      by_cases he : E i j
      · simpa only [if_pos he] using h i j he
      · simp [he]
    exact (not_lt_of_ge hh) hpos
  obtain ⟨i, k, he, hg⟩ := hex
  have hfpos : 0 < f i k := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (le_max_right _ _))) hg
  have hcredit : 0 < w d - min (w d) (p i) - (p k - min (w d) (p k)) := by
    by_contra! hn
    simp [g, max_eq_right hn] at hg
  have htail : p i < w d := by
    by_contra! hn
    rw [min_eq_left hn] at hcredit
    linarith [min_le_right (w d) (p k)]
  have hhead : p k < 2 * w d := by
    have ht : 0 ≤ min (w d) (p i) := le_min (hw d) (hp i)
    linarith [min_le_left (w d) (p k)]
  refine ⟨i, k, he, hfpos, ?_, hhead, ?_⟩
  · by_contra hn
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    exact (not_lt_of_ge ((hmin j).trans
      (Finset.single_le_sum (f := w) (fun v _ => hw v) hj))) htail
  · have hsum : ((K k).card : ℚ) * w d ≤ p k := by
      have hh := Finset.sum_le_sum (s := K k) (fun j _ => hmin j)
      simpa [p, Finset.sum_const, nsmul_eq_mul] using hh
    by_contra! hn
    have htwo : 2 ≤ (K k).card := by omega
    have htwo' : (2 : ℚ) ≤ ((K k).card : ℚ) := by exact_mod_cast htwo
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right htwo' (hw d)).trans hsum)) hhead

end DeletionPartner



end Problem
