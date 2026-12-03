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

namespace DeletionCirculation

open _root_.Problem.Problem

def cut {V : Type} (r : V → V → Prop) (d a b : V) : Prop :=
  a ≠ d ∧ b ≠ d ∧ r a b

noncomputable def privateSet {V : Type} [Fintype V] (r : V → V → Prop) (d i : V) :
    Finset V := by
  classical
  exact (secondNeighbors r i).filter (fun j => j ≠ d ∧ j ∉ secondNeighbors (cut r d) i)

variable {V : Type} [Fintype V] {r : V → V → Prop} {d i j : V}

theorem mem_first : j ∈ firstNeighbors r i ↔ r i j := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

theorem mem_second : j ∈ secondNeighbors r i ↔
    j ≠ i ∧ ¬ r i j ∧ ∃ a, r i a ∧ r a j := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

theorem mem_private : j ∈ privateSet r d i ↔
    j ∈ secondNeighbors r i ∧ j ≠ d ∧ j ∉ secondNeighbors (cut r d) i := by
  classical
  exact Finset.mem_filter

theorem private_iff (hi : i ≠ d) :
    j ∈ privateSet r d i ↔ j ∈ secondNeighbors r i ∧ j ≠ d ∧
      ∀ a, r i a → r a j → a = d := by
  rw [mem_private]
  constructor
  · rintro ⟨hs, hj, hn⟩
    obtain ⟨hji, hij, _⟩ := mem_second.mp hs
    refine ⟨hs, hj, fun a hia haj => ?_⟩
    by_contra ha
    exact hn (mem_second.mpr
      ⟨hji, fun h => hij h.2.2, a, ⟨hi, ha, hia⟩, ha, hj, haj⟩)
  · rintro ⟨hs, hj, hall⟩
    refine ⟨hs, hj, fun hc => ?_⟩
    obtain ⟨_, _, a, hia, haj⟩ := mem_second.mp hc
    exact hia.2.1 (hall a hia.2.2 haj.2.2)

theorem private_arcs (hi : i ≠ d) (hp : j ∈ privateSet r d i) :
    r i d ∧ r d j := by
  obtain ⟨hs, _, hall⟩ := (private_iff hi).mp hp
  obtain ⟨_, _, a, hia, haj⟩ := mem_second.mp hs
  obtain rfl := hall a hia haj
  exact ⟨hia, haj⟩

theorem cut_second_sub (h : j ∈ secondNeighbors (cut r d) i) :
    j ∈ secondNeighbors r i := by
  obtain ⟨hji, hn, a, hia, haj⟩ := mem_second.mp h
  exact mem_second.mpr ⟨hji, fun hij => hn ⟨hia.1, haj.2.1, hij⟩,
    a, hia.2.2, haj.2.2⟩

noncomputable def ind (p : Prop) : ℚ := by
  classical
  exact if p then 1 else 0

theorem signed_eq (r : V → V → Prop) (i j : V) :
    (signedNeighbor r i j : ℚ) = ind (r i j) - ind (j ∈ secondNeighbors r i) := by
  classical
  by_cases hf : r i j <;> by_cases hs : j ∈ secondNeighbors r i <;>
    simp [signedNeighbor, mem_first, ind, hf, hs]

theorem entry (hi : i ≠ d) (j : V) :
    (signedNeighbor r i j : ℚ) = (signedNeighbor (cut r d) i j : ℚ) +
      ind (j = d) * (signedNeighbor r i d : ℚ) - ind (j ∈ privateSet r d i) := by
  classical
  by_cases hj : j = d
  · subst j
    have hc : (signedNeighbor (cut r d) i d : ℚ) = 0 := by
      simp [signed_eq, ind, mem_second, cut]
    simp [hc, ind, mem_private]
  · have hf : cut r d i j ↔ r i j := by simp [cut, hi, hj]
    by_cases ht : j ∈ secondNeighbors (cut r d) i
    · have hs := cut_second_sub ht
      simp [signed_eq, ind, hf, hj, mem_private, hs, ht]
    · by_cases hs : j ∈ secondNeighbors r i <;>
        simp [signed_eq, ind, hf, hj, mem_private, hs, ht]

noncomputable def gap (r : V → V → Prop) (w : V → ℚ) (i : V) : ℚ :=
  ∑ j, (signedNeighbor r i j : ℚ) * w j

theorem row_identity (hi : i ≠ d) (w : V → ℚ) :
    gap r w i = gap (cut r d) w i + signedNeighbor r i d * w d -
      (privateSet r d i).sum w := by
  classical
  have he (j : V) : (signedNeighbor r i j : ℚ) * w j =
      (signedNeighbor (cut r d) i j : ℚ) * w j +
      (if j = d then (signedNeighbor r i d : ℚ) * w j else 0) -
      (if j ∈ privateSet r d i then w j else 0) := by
    conv_lhs => rw [entry hi j]
    unfold ind
    split_ifs <;> ring
  have hs : (∑ j : V, if j ∈ privateSet r d i then w j else 0) =
      (privateSet r d i).sum w := by
    rw [← Finset.sum_filter]
    have e : Finset.univ.filter (fun j : V => j ∈ privateSet r d i) = privateSet r d i := by
      ext j
      simp
    rw [e]
  unfold gap
  calc
    _ = _ := Finset.sum_congr rfl (fun j _ => he j)
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs]; simp

theorem arc_budget (h : cut r d i j) :
    ind (r j d) - ind (d ∈ secondNeighbors r i) ≤ ind (r i d ∧ r j d) := by
  classical
  by_cases hj : r j d
  · by_cases hi : r i d
    · by_cases hs : d ∈ secondNeighbors r i <;> simp [ind, hi, hj, hs]
    · have hs : d ∈ secondNeighbors r i :=
        mem_second.mpr ⟨Ne.symm h.1, hi, j, h.2.2, hj⟩
      simp [ind, hi, hj, hs]
  · by_cases hs : d ∈ secondNeighbors r i <;> simp [ind, hj, hs]

structure Data (r : V → V → Prop) (d : V) (f : V → V → ℚ) (y : V → ℚ) : Prop where
  nonneg : ∀ i j, 0 ≤ f i j
  support : ∀ i j, ¬ cut r d i j → f i j = 0
  outgoing : ∀ i, ∑ j, f i j = y i
  incoming : ∀ j, ∑ i, f i j = y j
  dual : ∀ j, (∑ i, y i * (signedNeighbor (cut r d) i j : ℚ)) ≤ 0

noncomputable def internal (r : V → V → Prop) (d : V) (f : V → V → ℚ) : ℚ :=
  ∑ i, ∑ j, f i j * ind (r i d ∧ r j d)

variable {f : V → V → ℚ} {y w : V → ℚ}

theorem column_budget (c : Data r d f y) :
    (∑ i, y i * (signedNeighbor r i d : ℚ)) ≤ internal r d f := by
  classical
  let a := fun i : V => ind (r i d)
  let b := fun i : V => ind (d ∈ secondNeighbors r i)
  have ha : (∑ i, ∑ j, f i j * a j) = ∑ j, y j * a j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, c.incoming]
  have hb : (∑ i, ∑ j, f i j * b i) = ∑ i, y i * b i := by
    simp_rw [← Finset.sum_mul, c.outgoing]
  calc
    _ = ∑ i, y i * (a i - b i) := by simp only [signed_eq, a, b]
    _ = ∑ i, ∑ j, f i j * (a j - b i) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ha, hb]
    _ ≤ _ := by
      unfold internal
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      by_cases h : cut r d i j
      · exact mul_le_mul_of_nonneg_left (arc_budget h) (c.nonneg i j)
      · simp [c.support i j h]

theorem budget (c : Data r d f y) (hw : ∀ j, 0 ≤ w j) :
    (∑ i, y i * gap r w i) ≤ w d * internal r d f -
      ∑ i, y i * (privateSet r d i).sum w := by
  classical
  have hz : y d = 0 := by
    rw [← c.outgoing d]
    exact Finset.sum_eq_zero (fun j _ => c.support d j (fun h => h.1 rfl))
  have hc : (∑ i, y i * gap (cut r d) w i) ≤ 0 := by
    calc
      _ = ∑ j, (∑ i, y i * (signedNeighbor (cut r d) i j : ℚ)) * w j := by
        simp only [gap, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ ≤ 0 := Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg (c.dual j) (hw j))
  have he (i : V) : y i * gap r w i =
      y i * gap (cut r d) w i + y i * (signedNeighbor r i d : ℚ) * w d -
      y i * (privateSet r d i).sum w := by
    by_cases h : i = d
    · subst i; simp [hz]
    · rw [row_identity h w]; ring
  calc
    _ = (∑ i, y i * gap (cut r d) w i) +
        (∑ i, y i * (signedNeighbor r i d : ℚ)) * w d -
        ∑ i, y i * (privateSet r d i).sum w := by
      simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right (column_budget c) (hw d)]

theorem clean_bypass_of_surplus (c : Data r d f y) (hw : ∀ j, 0 ≤ w j)
    (hmin : ∀ j, w d ≤ w j) (hpos : 0 < ∑ i, y i * gap r w i) :
    ∃ i k, 0 < f i k ∧ cut r d i k ∧ r i d ∧ r k d ∧ privateSet r d i = ∅ := by
  classical
  by_contra hn
  have cost (i j : V) : w d * (f i j * ind (r i d ∧ r j d)) ≤
      f i j * (privateSet r d i).sum w := by
    have hz : 0 ≤ (privateSet r d i).sum w := Finset.sum_nonneg (fun k _ => hw k)
    by_cases hij : r i d ∧ r j d
    · by_cases hf : 0 < f i j
      · have ha : cut r d i j := by
          by_contra h
          exact hf.ne' (c.support i j h)
        have hne : (privateSet r d i).Nonempty := Finset.nonempty_iff_ne_empty.mpr
          (fun he => hn ⟨i, j, hf, ha, hij.1, hij.2, he⟩)
        obtain ⟨u, hu⟩ := hne
        have hle : w d ≤ (privateSet r d i).sum w :=
          (hmin u).trans (Finset.single_le_sum (f := w) (fun k _ => hw k) hu)
        simpa [ind, hij, mul_comm (w d)] using mul_le_mul_of_nonneg_left hle (c.nonneg i j)
      · have hzero := le_antisymm (le_of_not_gt hf) (c.nonneg i j)
        simp [hzero]
    · simp [ind, hij, mul_nonneg (c.nonneg i j) hz]
  have hbound : w d * internal r d f ≤ ∑ i, y i * (privateSet r d i).sum w := by
    calc
      _ = ∑ i, ∑ j, w d * (f i j * ind (r i d ∧ r j d)) := by
        simp only [internal, Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, f i j * (privateSet r d i).sum w :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => cost i j))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_mul, c.outgoing]
  linarith [budget c hw]

theorem clean_bypass (c : Data r d f y) (hw : ∀ j, 0 ≤ w j)
    (hmin : ∀ j, w d ≤ w j) (hy : ∃ i, 0 < y i) (hg : ∀ i, 0 < gap r w i) :
    ∃ i k, 0 < f i k ∧ cut r d i k ∧ r i d ∧ r k d ∧ privateSet r d i = ∅ := by
  classical
  have hnny (i : V) : 0 ≤ y i := by
    rw [← c.outgoing i]
    exact Finset.sum_nonneg (fun j _ => c.nonneg i j)
  obtain ⟨v, hv⟩ := hy
  exact clean_bypass_of_surplus c hw hmin
    (Finset.sum_pos' (fun i _ => mul_nonneg (hnny i) (hg i).le)
      ⟨v, Finset.mem_univ _, mul_pos hv (hg v)⟩)

end DeletionCirculation



end Problem
