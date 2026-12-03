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

namespace HallPrivate

noncomputable def redundant {V : Type} [Fintype V] (r : V → V → Prop)
    (v : V) : Finset V := by
  classical
  exact (firstNeighbors r v).filter (fun x =>
    ∀ b ∈ secondNeighbors r v, ∃ a, a ≠ x ∧ r v a ∧ r a b)

theorem private_witness {V : Type} [Fintype V] {r : V → V → Prop} {v x : V}
    (hx : x ∈ firstNeighbors r v) (hn : x ∉ redundant r v) :
    ∃ b ∈ secondNeighbors r v, r x b ∧ ∀ a, r v a → r a b → a = x := by
  classical
  have hn' : ¬ ∀ b ∈ secondNeighbors r v, ∃ a, a ≠ x ∧ r v a ∧ r a b :=
    fun h => hn (Finset.mem_filter.mpr ⟨hx, h⟩)
  push_neg at hn'
  obtain ⟨b, hb, huniq⟩ := hn'
  have hu (a : V) (hva : r v a) (hab : r a b) : a = x := by
    by_contra hne
    exact huniq a hne hva hab
  have hp : ∃ a, r v a ∧ r a b := by
    simpa only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact hb.2.2
  obtain ⟨a, hva, hab⟩ := hp
  exact ⟨b, hb, hu a hva hab ▸ hab, hu⟩

theorem private_injection {V : Type} [Fintype V] [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) {v u : V} (hvu : r v u) :
    (firstNeighbors r u \ redundant r v).card ≤ (secondNeighbors r v).card := by
  classical
  let F := firstNeighbors r v
  let M := redundant r v
  let E := firstNeighbors r u
  let S := secondNeighbors r v
  have mf (a b : V) : b ∈ firstNeighbors r a ↔ r a b := by simp [firstNeighbors]
  have hw (x : V) (hx : x ∈ F ∧ x ∉ M) :
      ∃ b ∈ S, r x b ∧ ∀ a, r v a → r a b → a = x :=
    private_witness hx.1 hx.2
  let g (x : V) : V := if hx : x ∈ F ∧ x ∉ M then (hw x hx).choose else x
  have hg (x : V) (hx : x ∈ F ∧ x ∉ M) :
      g x ∈ S ∧ r x (g x) ∧ ∀ a, r v a → r a (g x) → a = x := by
    simpa only [g, dif_pos hx] using (hw x hx).choose_spec
  have hfix (x : V) (hx : x ∉ F) : g x = x := by simp [g, hx]
  have hmiss (x : V) (hx : x ∈ F ∧ x ∉ M) (he : x ∈ E) : ¬ r u (g x) := by
    intro hux
    have eq := (hg x hx).2.2 u hvu hux
    exact hr.loopless x (eq ▸ (mf u x).mp he)
  change (E \ M).card ≤ S.card
  apply Finset.card_le_card_of_injOn g
  · intro x hx
    obtain ⟨he, hm⟩ := Finset.mem_sdiff.mp hx
    by_cases hf : x ∈ F
    · exact (hg x ⟨hf, hm⟩).1
    · rw [hfix x hf]
      have hux := (mf u x).mp he
      have hne : x ≠ v := fun eq => hr.asymmetric hvu (eq ▸ hux)
      have hn : ¬ r v x := fun hvx => hf ((mf v x).mpr hvx)
      simpa only [S, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] using
        (show x ≠ v ∧ ¬ r v x ∧ ∃ a, r v a ∧ r a x from ⟨hne, hn, u, hvu, hux⟩)
  · intro x hx y hy eq
    obtain ⟨hex, hmx⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hey, hmy⟩ := Finset.mem_sdiff.mp hy
    by_cases hfx : x ∈ F
    · by_cases hfy : y ∈ F
      · apply (hg y ⟨hfy, hmy⟩).2.2 x ((mf v x).mp hfx)
        rw [← eq]
        exact (hg x ⟨hfx, hmx⟩).2.1
      · rw [hfix y hfy] at eq
        exact (hmiss x ⟨hfx, hmx⟩ hex (eq.symm ▸ (mf u y).mp hey)).elim
    · by_cases hfy : y ∈ F
      · rw [hfix x hfx] at eq
        exact (hmiss y ⟨hfy, hmy⟩ hey (eq ▸ (mf u x).mp hex)).elim
      · simpa only [hfix x hfx, hfix y hfy] using eq

theorem common_redundant_bound {V : Type} [Fintype V] [DecidableEq V]
    {r : V → V → Prop} (hr : IsOriented r) {v u : V} (hvu : r v u) :
    (firstNeighbors r u).card ≤ (secondNeighbors r v).card +
      (firstNeighbors r u ∩ redundant r v).card := by
  classical
  let E := firstNeighbors r u
  let M := redundant r v
  have he : E = (E \ M) ∪ (E ∩ M) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hc : E.card ≤ (E \ M).card + (E ∩ M).card := calc
    E.card = ((E \ M) ∪ (E ∩ M)).card := congrArg Finset.card he
    _ ≤ _ := Finset.card_union_le _ _
  exact hc.trans (Nat.add_le_add_right (private_injection hr hvu) _)

end HallPrivate



end Problem
