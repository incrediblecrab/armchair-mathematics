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

namespace HallSlack

theorem paired_hall {I V : Type} [Fintype I] [DecidableEq V] (t : I → Finset V) :
    (∀ s : Finset I, 2 * s.card ≤ (s.biUnion t).card) ↔
    ∃ f : I × Bool → V, Function.Injective f ∧ ∀ a, f a ∈ t a.1 := by
  classical
  let t' : I × Bool → Finset V := fun a => t a.1
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective' t']
  constructor
  · intro h s
    let u := s.image Prod.fst
    have hs : s ⊆ u ×ˢ (Finset.univ : Finset Bool) := fun a ha =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_univ _⟩
    have hu : u.biUnion t ⊆ s.biUnion t' := by
      intro w hw
      obtain ⟨i, hi, hw⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_biUnion.mpr ⟨a, ha, hw⟩
    have hcard := Finset.card_le_card hs
    simp [Nat.mul_comm] at hcard
    exact hcard.trans ((h u).trans (Finset.card_le_card hu))
  · intro h s
    let u := s ×ˢ (Finset.univ : Finset Bool)
    have hu : u.biUnion t' ⊆ s.biUnion t := by
      intro w hw
      obtain ⟨a, ha, hw⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_biUnion.mpr ⟨a.1, (Finset.mem_product.mp ha).1, hw⟩
    simpa [u, Nat.mul_comm] using (h u).trans (Finset.card_le_card hu)

theorem avoid_iff {I V : Type} [Fintype I] [DecidableEq V] (t : I → Finset V)
    (h : ∀ s : Finset I, 2 * s.card ≤ (s.biUnion t).card) (y : V) :
    (∃ f : I × Bool → V, Function.Injective f ∧ ∀ a, f a ∈ t a.1 ∧ f a ≠ y) ↔
    ∀ s : Finset I, 2 * s.card = (s.biUnion t).card → y ∉ s.biUnion t := by
  classical
  let t' : I → Finset V := fun i => (t i).erase y
  have he (s : Finset I) : s.biUnion t' = (s.biUnion t).erase y := by
    ext z
    simp only [Finset.mem_biUnion, t', Finset.mem_erase]
    aesop
  constructor
  · rintro ⟨f, hf, hm⟩ s hs hy
    have hc := (paired_hall t').mpr ⟨f, hf,
      fun a => Finset.mem_erase.mpr ⟨(hm a).2, (hm a).1⟩⟩ s
    rw [he, Finset.card_erase_of_mem hy] at hc
    have hp := Finset.card_pos.mpr ⟨y, hy⟩
    omega
  · intro ht
    have hc (s : Finset I) : 2 * s.card ≤ (s.biUnion t').card := by
      rw [he]
      by_cases hy : y ∈ s.biUnion t
      · rw [Finset.card_erase_of_mem hy]
        have hn : 2 * s.card ≠ (s.biUnion t).card := fun e => ht s e hy
        have := h s
        omega
      · simpa [Finset.erase_eq_of_notMem hy] using h s
    obtain ⟨f, hf, hm⟩ := (paired_hall t').mp hc
    exact ⟨f, hf, fun a => ⟨(Finset.mem_erase.mp (hm a)).2, (Finset.mem_erase.mp (hm a)).1⟩⟩

theorem tight_union {I V : Type} [DecidableEq I] [DecidableEq V] (t : I → Finset V)
    (h : ∀ s : Finset I, 2 * s.card ≤ (s.biUnion t).card) {a b : Finset I}
    (ha : 2 * a.card = (a.biUnion t).card) (hb : 2 * b.card = (b.biUnion t).card) :
    2 * (a ∪ b).card = ((a ∪ b).biUnion t).card := by
  classical
  have hu : (a ∪ b).biUnion t = a.biUnion t ∪ b.biUnion t := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_union]
    aesop
  have hi : (a ∩ b).biUnion t ⊆ a.biUnion t ∩ b.biUnion t := by
    intro w hw
    obtain ⟨j, hj, hjw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨ha', hb'⟩ := Finset.mem_inter.mp hj
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, ha', hjw⟩,
      Finset.mem_biUnion.mpr ⟨j, hb', hjw⟩⟩
  have h₁ := Finset.card_union_add_card_inter a b
  have h₂ := Finset.card_union_add_card_inter (a.biUnion t) (b.biUnion t)
  have h₃ := (h (a ∩ b)).trans (Finset.card_le_card hi)
  have h₄ := h (a ∪ b)
  rw [hu] at h₄ ⊢
  omega

end HallSlack



end Problem
