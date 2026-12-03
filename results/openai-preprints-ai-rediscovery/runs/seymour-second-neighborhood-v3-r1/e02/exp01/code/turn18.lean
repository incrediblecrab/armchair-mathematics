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

namespace HallAlternating

def Step {I V : Type} (t : I → Finset V) (m : I × Bool → V) (w y : V) : Prop :=
  ∃ p : I × Bool, w ∈ t p.1 ∧ m p = y

-- R is the full right side, including the one exposed right z. The owners
-- are the retained intermediates; their two slots have identical eligibility.
theorem alternating_certificate {I V : Type} [Fintype I] [DecidableEq V]
    (t : I → Finset V) (R : Finset V) (m : I × Bool → V) (z : V)
    (ht : ∀ i, t i ⊆ R) (hi : Function.Injective m)
    (hm : ∀ p : I × Bool, m p ∈ t p.1) (hz : ∀ p, m p ≠ z)
    (hfull : ∀ w ∈ R, w = z ∨ ∃ p, m p = w) :
    ∃ B : Finset I, 2 * B.card = (B.biUnion t).card ∧
      (∀ w ∈ R, w ∈ B.biUnion t ↔ ¬ Relation.ReflTransGen (Step t m) z w) ∧
      (∀ A : Finset I, 2 * A.card = (A.biUnion t).card → A ⊆ B) := by
  classical
  let path := Relation.ReflTransGen (Step t m) z
  let B := Finset.univ.filter (fun i : I => ¬ path (m (i, false)))
  have mb (i : I) : i ∈ B ↔ ¬ path (m (i, false)) := by simp [B]
  let image (A : Finset I) := (A ×ˢ (Finset.univ : Finset Bool)).image m
  have count (A : Finset I) : (image A).card = 2 * A.card := by
    simp [image, Finset.card_image_of_injective _ hi, Nat.mul_comm]
  have sub (A : Finset I) : image A ⊆ A.biUnion t := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_biUnion.mpr ⟨p.1, (Finset.mem_product.mp hp).1, hm p⟩
  have from_owner (p : I × Bool) : path (m (p.1, false)) → path (m p) :=
    fun h => h.tail ⟨p, hm (p.1, false), rfl⟩
  have dead (w : V) (hw : w ∈ B.biUnion t) : ¬ path w := by
    obtain ⟨i, hiB, hwi⟩ := Finset.mem_biUnion.mp hw
    exact fun h => (mb i).mp hiB (h.tail ⟨(i, false), hwi, rfl⟩)
  have matched_dead (w : V) (hw : w ∈ R) (hn : ¬ path w) : w ∈ image B := by
    rcases hfull w hw with rfl | ⟨p, rfl⟩
    · exact (hn Relation.ReflTransGen.refl).elim
    · have hp := (mb p.1).mpr (fun h => hn (from_owner p h))
      exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩, rfl⟩
  have contained (A : Finset I) : A.biUnion t ⊆ R := by
    intro w hw
    obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hw
    exact ht i hwi
  have eqB : B.biUnion t = image B := Finset.Subset.antisymm
    (fun w hw => matched_dead w (contained B hw) (dead w hw)) (sub B)
  refine ⟨B, by rw [eqB, count], fun w hw =>
    ⟨dead w, fun hn => sub B (matched_dead w hw hn)⟩, ?_⟩
  intro A hA
  have eqA : A.biUnion t = image A :=
    (Finset.eq_of_subset_of_card_le (sub A) (by rw [count, hA])).symm
  have avoid {w : V} (h : path w) : w ∉ A.biUnion t := by
    induction h with
    | refl =>
      intro hw
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (eqA ▸ hw)
      exact hz p hp
    | tail _ step ih =>
      obtain ⟨p, hw, rfl⟩ := step
      intro hp
      obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp (eqA ▸ hp)
      have hqa := (Finset.mem_product.mp hq).1
      obtain rfl := hi eq
      exact ih (Finset.mem_biUnion.mpr ⟨q.1, hqa, hw⟩)
  intro i hia
  apply (mb i).mpr
  exact fun hp => avoid hp (Finset.mem_biUnion.mpr ⟨i, hia, hm (i, false)⟩)

end HallAlternating



end Problem
