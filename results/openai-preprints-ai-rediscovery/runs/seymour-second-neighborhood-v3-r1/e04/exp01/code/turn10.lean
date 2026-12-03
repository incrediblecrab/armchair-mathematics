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

namespace OneDirtyRatio

variable {V : Type*} [DecidableEq V]

def admissible (v w : V) (d : ℚ) (a T : V → ℚ) (q : ℚ) : Prop :=
  0 ≤ q ∧ d*q ≤ 1 ∧ ∀ j,
    (if j = v then 1 - d*q else 0) +
      q * (T j + (if j = w then 1 else 0)) ≤ a j

def leastShare (v : V) (d : ℚ) (a T : V → ℚ) : ℚ :=
  (1 - a v) / (d - T v)

theorem column_interval {v w : V} (hvw : v ≠ w)
    {d : ℚ} (hd : 0 < d) {a T : V → ℚ}
    (ha : ∀ j, 0 ≤ a j) (hv : a v < 1)
    (hs : ∀ j, T j + (if j = w then 1 else 0) ≤ d * a j) (q : ℚ) :
    admissible v w d a T q ↔ leastShare v d a T ≤ q ∧ d*q ≤ 1 := by
  have ht : T v ≤ d * a v := by simpa [hvw] using hs v
  have hden : 0 < d - T v := by
    have := mul_lt_mul_of_pos_left hv hd
    linarith
  have hpos : 0 < leastShare v d a T := div_pos (sub_pos.mpr hv) hden
  constructor
  · rintro ⟨_, hq, hcol⟩
    refine ⟨(div_le_iff₀ hden).mpr ?_, hq⟩
    have hj : 1 - d*q + q*T v ≤ a v := by simpa [hvw] using hcol v
    nlinarith
  · rintro ⟨hlo, hq⟩
    have hq0 := hpos.le.trans hlo
    refine ⟨hq0, hq, fun j => ?_⟩
    by_cases hj : j = v
    · subst j
      have h := (div_le_iff₀ hden).mp hlo
      simpa [hvw] using (show 1 - d*q + q*T v ≤ a v by nlinarith)
    · rw [if_neg hj, zero_add]
      calc
        _ ≤ q * (d * a j) := mul_le_mul_of_nonneg_left (hs j) hq0
        _ = (d*q) * a j := by ring
        _ ≤ 1 * a j := mul_le_mul_of_nonneg_right hq (ha j)
        _ = _ := one_mul _

theorem eliminate_share {v w : V} (hvw : v ≠ w)
    {d : ℚ} (hd : 0 < d) {a T : V → ℚ}
    (ha : ∀ j, 0 ≤ a j) (hv : a v < 1)
    (hs : ∀ j, T j + (if j = w then 1 else 0) ≤ d * a j)
    {Z : Type*} (slack loss : Z → ℚ) (hloss : ∀ z, 0 ≤ loss z) :
    (∃ q, admissible v w d a T q ∧ ∀ z, q * loss z ≤ slack z) ↔
      ∀ z, (1 - a v) * loss z ≤ (d - T v) * slack z := by
  have ht : T v ≤ d * a v := by simpa [hvw] using hs v
  have hden : 0 < d - T v := by
    have := mul_lt_mul_of_pos_left hv hd
    linarith
  let m := leastShare v d a T
  have hm : m * (d - T v) = 1 - a v := by
    dsimp [m, leastShare]
    field_simp [ne_of_gt hden]
  have hcap : d*m ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hden).mp
    calc
      (d*m) * (d - T v) = d * (1 - a v) := by rw [mul_assoc, hm]
      _ ≤ 1 * (d - T v) := by linarith
  have scale (z : Z) :
      m * loss z ≤ slack z ↔ (1 - a v) * loss z ≤ (d - T v) * slack z := by
    calc
      _ ↔ (m * loss z) * (d - T v) ≤ slack z * (d - T v) :=
        (mul_le_mul_iff_left₀ hden).symm
      _ ↔ _ := by rw [← hm]; constructor <;> intro h <;> linarith only [h]
  constructor
  · rintro ⟨q, hcol, htest⟩ z
    have hlo := ((column_interval hvw hd ha hv hs q).mp hcol).1
    exact (scale z).mp ((mul_le_mul_of_nonneg_right hlo (hloss z)).trans (htest z))
  · intro h
    exact ⟨m, (column_interval hvw hd ha hv hs m).mpr ⟨le_rfl, hcap⟩,
      fun z => (scale z).mpr (h z)⟩

-- Normalize β_u = 1 and write s = ∑_{k private at w} β_k.
-- Then z = BDe_u - s B_{·w}. The mixed slack is worst at maximal s.
theorem endpoint_iff {v w : V} (hvw : v ≠ w)
    {d : ℚ} (hd : 0 < d) {a T : V → ℚ}
    (ha : ∀ j, 0 ≤ a j) (hv : a v < 1)
    (hs : ∀ j, T j + (if j = w then 1 else 0) ≤ d * a j)
    (S : Set ℚ) {R : ℚ} (hR : R ∈ S) (hmax : ∀ s ∈ S, s ≤ R)
    (G F : ℚ) (hloss : 0 ≤ F - (T w + 1)*R) :
    (∃ q, admissible v w d a T q ∧
      ∀ s ∈ S, q*(F - (T w + 1)*s) ≤ G - a w*s) ↔
    (1 - a v)*(F - (T w + 1)*R) ≤ (d - T v)*(G - a w*R) := by
  let slack (_ : Unit) := G - a w*R
  let loss (_ : Unit) := F - (T w + 1)*R
  have one := eliminate_share hvw hd ha hv hs slack loss (fun _ => hloss)
  constructor
  · rintro ⟨q, hq, ht⟩
    exact (one.mp ⟨q, hq, fun _ => ht R hR⟩) ()
  · intro h
    obtain ⟨q, hq, ht⟩ := one.mpr (fun _ => h)
    have hEnd : q*(F - (T w + 1)*R) ≤ G - a w*R := ht ()
    have hw : T w + 1 ≤ d * a w := by simpa using hs w
    have slope : q*(T w + 1) ≤ a w := calc
      _ ≤ q*(d * a w) := mul_le_mul_of_nonneg_left hw hq.1
      _ = (d*q)*a w := by ring
      _ ≤ 1*a w := mul_le_mul_of_nonneg_right hq.2.1 (ha w)
      _ = _ := one_mul _
    refine ⟨q, hq, fun s hs' => ?_⟩
    have shift := mul_nonneg (sub_nonneg.mpr slope) (sub_nonneg.mpr (hmax s hs'))
    linarith only [hEnd, shift]

end OneDirtyRatio



end Problem
