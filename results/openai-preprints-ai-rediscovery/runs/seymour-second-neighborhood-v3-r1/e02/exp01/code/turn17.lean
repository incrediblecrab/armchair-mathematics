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

namespace HallRoot

noncomputable def C {V : Type} [Fintype V] (r : V → V → Prop) (T : Finset V) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun w => w ∈ T ∨ ∃ u ∈ T, r u w)

theorem memC {V : Type} [Fintype V] {r : V → V → Prop} {T : Finset V} {w : V} :
    w ∈ C r T ↔ w ∈ T ∨ ∃ u ∈ T, r u w := by
  classical
  simp [C]

-- M consists of the owners which do not have a private right outside F.
-- The conclusion counts the distinct heads in A entered from its complement.
theorem cut_bound {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    (F M : Finset V) (g : ℕ) (hg : (C r F).card + g = 2 * F.card)
    (hall : ∀ T ⊆ F, T ≠ F → 2 * T.card ≤ (C r T).card)
    (priv : ∀ x ∈ F, x ∉ M → ∃ b, b ∉ F ∧ r x b ∧ ∀ z ∈ F, r z b → z = x)
    (A : Finset V) (hA : A ⊆ F) (hne : A.Nonempty) :
    g ≤ (A ∩ M).card + (A ∩ C r (F \ A)).card := by
  classical
  let T := F \ A
  let K := A \ M
  let D := A \ C r T
  have ht : T ⊆ F := Finset.sdiff_subset
  have hta : ∀ {u}, u ∈ T → u ∉ A := fun h => (Finset.mem_sdiff.mp h).2
  have hne' : T ≠ F := by
    obtain ⟨x, hx⟩ := hne
    intro e
    have h : x ∈ T := e.symm ▸ hA hx
    exact hta h hx
  have hmono : C r T ⊆ C r F := by
    intro w hw
    rcases memC.mp hw with h | ⟨z, hz, hzw⟩
    · exact memC.mpr (.inl (ht h))
    · exact memC.mpr (.inr ⟨z, ht hz, hzw⟩)
  have hw (x : V) (hx : x ∈ K) :
      ∃ b, b ∉ F ∧ r x b ∧ ∀ z ∈ F, r z b → z = x :=
    priv x (hA (Finset.mem_sdiff.mp hx).1) (Finset.mem_sdiff.mp hx).2
  let p (x : V) : V := if hx : x ∈ K then (hw x hx).choose else x
  have hp (x : V) (hx : x ∈ K) :
      p x ∉ F ∧ r x (p x) ∧ ∀ z ∈ F, r z (p x) → z = x := by
    simpa only [p, dif_pos hx] using (hw x hx).choose_spec
  let L := C r F \ C r T
  have loss : K.card ≤ (L \ D).card := by
    apply Finset.card_le_card_of_injOn p
    · intro x hx
      have hxA := (Finset.mem_sdiff.mp hx).1
      obtain ⟨hn, hr, hu⟩ := hp x hx
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_sdiff.mpr ⟨memC.mpr (.inr ⟨x, hA hxA, hr⟩), ?_⟩,
        fun h => hn (hA (Finset.mem_sdiff.mp h).1)⟩
      intro h
      rcases memC.mp h with h | ⟨z, hz, hzp⟩
      · exact hn (ht h)
      · exact hta hz ((hu z (ht hz) hzp).symm ▸ hxA)
    · intro x hx y hy e
      apply (hp y hy).2.2 x (hA (Finset.mem_sdiff.mp hx).1)
      rw [← e]
      exact (hp x hx).2.1
  have hdl : D ⊆ L := by
    intro x hx
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨memC.mpr (.inl (hA ha)), hn⟩
  have h₁ : (L \ D).card + D.card = L.card := Finset.card_sdiff_add_card_eq_card hdl
  have h₂ : L.card + (C r T).card = (C r F).card := Finset.card_sdiff_add_card_eq_card hmono
  have h₃ : T.card + A.card = F.card := Finset.card_sdiff_add_card_eq_card hA
  have part (a b : Finset V) : (a \ b).card + (a ∩ b).card = a.card := by
    have e : (a \ b) ∪ (a ∩ b) = a := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hd : Disjoint (a \ b) (a ∩ b) :=
      Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp h').2
    rw [← Finset.card_union_of_disjoint hd, e]
  have h₄ : K.card + (A ∩ M).card = A.card := part A M
  have h₅ : D.card + (A ∩ C r T).card = A.card := part A (C r T)
  have h₆ := hall T ht hne'
  change g ≤ (A ∩ M).card + (A ∩ C r T).card
  omega

theorem reachable_from_redundant {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (F M : Finset V) (hM : M ⊆ F)
    (g : ℕ) (hg : (C r F).card + g = 2 * F.card) (hpos : 0 < g)
    (hall : ∀ T ⊆ F, T ≠ F → 2 * T.card ≤ (C r T).card)
    (priv : ∀ x ∈ F, x ∉ M → ∃ b, b ∉ F ∧ r x b ∧ ∀ z ∈ F, r z b → z = x) :
    ∀ x ∈ F, ∃ m ∈ M, Relation.ReflTransGen (fun u w => r u w ∧ w ∈ F) m x := by
  classical
  let path := Relation.ReflTransGen (fun u w => r u w ∧ w ∈ F)
  let A := F.filter (fun x => ¬ ∃ m ∈ M, path m x)
  have ha (x : V) : x ∈ A ↔ x ∈ F ∧ ¬ ∃ m ∈ M, path m x := Finset.mem_filter
  have hm : A ∩ M = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx, hM'⟩ := Finset.mem_inter.mp hx
    exact ((ha x).mp hx).2 ⟨x, hM', Relation.ReflTransGen.refl⟩
  have he : A ∩ C r (F \ A) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx, hr⟩ := Finset.mem_inter.mp hx
    rcases memC.mp hr with h | ⟨z, hz, hzx⟩
    · exact (Finset.mem_sdiff.mp h).2 hx
    · obtain ⟨hzF, hn⟩ := Finset.mem_sdiff.mp hz
      have hp : ∃ m ∈ M, path m z := by
        by_contra h
        exact hn ((ha z).mpr ⟨hzF, h⟩)
      obtain ⟨m, hm', hp⟩ := hp
      exact ((ha x).mp hx).2 ⟨m, hm', hp.tail ⟨hzx, ((ha x).mp hx).1⟩⟩
  intro x hx
  by_contra hn
  have h := cut_bound r F M g hg hall priv A (Finset.filter_subset _ _)
    ⟨x, (ha x).mpr ⟨hx, hn⟩⟩
  rw [hm, he] at h
  simp at h
  omega

end HallRoot



end Problem
