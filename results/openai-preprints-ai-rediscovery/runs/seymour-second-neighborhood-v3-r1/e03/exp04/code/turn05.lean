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

open scoped Pointwise

namespace OrbitGap

abbrev Off (I : Type) (p : ℕ) := I → I → Finset (ZMod p)

def rel {I : Type} {p : ℕ} (A : Off I p) (a b : I × ZMod p) : Prop :=
  b.2 - a.2 ∈ A a.1 b.1

def ball {I : Type} [Fintype I] {p : ℕ} (A : Off I p) (i j : I) : Finset (ZMod p) :=
  A i j ∪ Finset.univ.biUnion (fun k => A i k + A k j)

def q {I : Type} [Fintype I] {p : ℕ} (A : Off I p) (i j : I) : ℤ :=
  2 * ((A i j).card : ℤ) - (ball A i j).card

section
variable {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime]
variable (A : Off I p) (h : IsOriented (rel A))

theorem direct (i j : I) : A i j ⊆ ball A i j := fun _ hd =>
  Finset.mem_union.mpr (Or.inl hd)

theorem via (i k j : I) : A i k + A k j ⊆ ball A i j := fun _ hd =>
  Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hd⟩))

theorem grow {s t b : Finset (ZMod p)} (hz : 0 ∉ s) (ht : t.Nonempty)
    (htb : t ⊆ b) (hst : s + t ⊆ b) :
    min p (s.card + t.card) ≤ b.card := by
  have hs : (insert (0 : ZMod p) s).Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have sub : insert 0 s + t ⊆ b := by
    intro d hd
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hd
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simpa only [zero_add] using htb hv
    · exact hst (Finset.mem_add.mpr ⟨_, hu, _, hv, rfl⟩)
  have hd := ZMod.cauchy_davenport (Fact.out : p.Prime) hs ht
  have hc : (insert 0 s).card = s.card + 1 := by simp [hz]
  rw [hc] at hd
  have hu := Finset.card_le_card sub
  omega

include h

theorem zero_absent (i : I) : 0 ∉ A i i := by
  simpa [rel] using h.loopless (i, 0)

theorem opposite {i j : I} {d : ZMod p} (hd : d ∈ A i j) : -d ∉ A j i := by
  have e : rel A (i, 0) (j, d) := by simpa [rel] using hd
  simpa [rel] using h.asymmetric e

theorem disj (i j : I) : Disjoint (A i j) (-(A j i)) := by
  refine Finset.disjoint_left.mpr ?_
  intro a ha hn
  obtain ⟨b, hb, rfl⟩ := Finset.mem_neg.mp hn
  exact opposite A h hb ha

theorem pair_cap (i j : I) : (A i j).card + (A j i).card ≤ p := by
  have hu := Finset.card_le_univ (A i j ∪ -(A j i))
  simpa only [ZMod.card, Finset.card_union_of_disjoint (disj A h i j), Finset.card_neg] using hu

theorem self_cap (i : I) : 2 * (A i i).card + 1 ≤ p := by
  have hz : (0 : ZMod p) ∉ A i i ∪ -(A i i) := by
    intro ht
    rcases Finset.mem_union.mp ht with ha | hn
    · exact zero_absent A h i ha
    · obtain ⟨b, hb, he⟩ := Finset.mem_neg.mp hn
      have eb : b = 0 := by simpa using he
      exact zero_absent A h i (eb ▸ hb)
  have hu := Finset.card_le_univ (insert (0 : ZMod p) (A i i ∪ -(A i i)))
  simp [hz, ZMod.card, Finset.card_union_of_disjoint (disj A h i i)] at hu
  omega

theorem self_bound (i : I) : 2 * (A i i).card ≤ (ball A i i).card := by
  let T := insert (0 : ZMod p) (A i i)
  have hT : T.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have ct : T.card = (A i i).card + 1 := by simp [T, zero_absent A h i]
  have sub : T + T ⊆ insert 0 (ball A i i) := by
    intro d hd
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hd
    simp only [T, Finset.mem_insert] at hu hv ⊢
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact Or.inl (zero_add _)
    · exact Or.inr (by simpa only [zero_add] using direct A i i hv)
    · exact Or.inr (by simpa only [add_zero] using direct A i i hu)
    · exact Or.inr (via A i i i (Finset.mem_add.mpr ⟨_, hu, _, hv, rfl⟩))
  have hd := ZMod.cauchy_davenport (Fact.out : p.Prime) hT hT
  rw [ct] at hd
  have hl := Finset.card_le_card sub
  have hh := Finset.card_insert_le (0 : ZMod p) (ball A i i)
  have hc := self_cap A h i
  omega

theorem cross_bound (i j : I) (hx : 0 < (A i j).card) :
    min p ((A i j).card + max (A i i).card (A j j).card) ≤ (ball A i j).card := by
  have ht := Finset.card_pos.mp hx
  have ha := grow (zero_absent A h i) ht (direct A i j) (via A i i j)
  have sub : A j j + A i j ⊆ ball A i j := by
    rw [add_comm]
    exact via A i j j
  have hb := grow (zero_absent A h j) ht (direct A i j) sub
  omega

theorem return_bound (i j : I) (hx : 0 < (A i j).card) (hy : 0 < (A j i).card) :
    (A i j).card + (A j i).card - 1 ≤ (ball A i i).card := by
  have hd := ZMod.cauchy_davenport (Fact.out : p.Prime)
    (Finset.card_pos.mp hx) (Finset.card_pos.mp hy)
  have hh := Finset.card_le_card (via A i j i)
  have hc := pair_cap A h i j
  omega

theorem small {i j : I} (hxy : (A i j).card ≤ (A j i).card)
    (hxm : (A i j).card ≤ max (A i i).card (A j j).card) : q A i j ≤ 0 := by
  have hc := pair_cap A h i j
  unfold q
  by_cases hx : 0 < (A i j).card
  · have hb := cross_bound A h i j hx
    omega
  · omega

theorem large {i j : I} (hx : max (A i i).card (A j j).card < (A i j).card)
    (hy : max (A i i).card (A j j).card < (A j i).card) :
    q A i i + q A j i ≤ 0 := by
  have hc := pair_cap A h i j
  have hxp : 0 < (A i j).card := by omega
  have hyp : 0 < (A j i).card := by omega
  have hd := return_bound A h i j hxp hyp
  have ho := cross_bound A h j i hyp
  unfold q
  omega

theorem mem_second (a b : I × ZMod p) :
    b ∈ secondNeighbors (rel A) a ↔ b.2 - a.2 ∈ ball A a.1 b.1 \ A a.1 b.1 := by
  classical
  simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, ball, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨_, hn, c, hac, hcb⟩
    refine ⟨Or.inr ⟨c.1, Finset.mem_add.mpr ⟨_, hac, _, hcb, ?_⟩⟩, hn⟩
    abel
  · rintro ⟨hd, hn⟩
    obtain ⟨k, hk⟩ := hd.resolve_left hn
    obtain ⟨s, hs, t, ht, he⟩ := Finset.mem_add.mp hk
    let c : I × ZMod p := (k, a.2 + s)
    have hac : rel A a c := by simpa [rel, c] using hs
    have hcb : rel A c b := by
      change b.2 - (a.2 + s) ∈ A k b.1
      rwa [show b.2 - (a.2 + s) = t by linear_combination -he]
    exact ⟨fun e => h.asymmetric hac (e ▸ hcb), hn, c, hac, hcb⟩

theorem column_layer (i : I) (b : I × ZMod p) :
    (∑ d : ZMod p, Problem.signedNeighbor (rel A) (i,d) b) = q A i b.1 := by
  classical
  let f (z : ZMod p) : ℤ :=
    (if z ∈ A i b.1 then 1 else 0) -
    (if z ∈ ball A i b.1 \ A i b.1 then 1 else 0)
  have e (d : ZMod p) : Problem.signedNeighbor (rel A) (i,d) b = f (b.2 - d) := by
    simp only [Problem.signedNeighbor, f, mem_second A h, firstNeighbors,
      Finset.mem_filter, Finset.mem_univ, true_and, rel]
  have cnt (s : Finset (ZMod p)) :
      (∑ d : ZMod p, if d ∈ s then (1 : ℤ) else 0) = (s.card : ℤ) := by
    have hf : Finset.univ.filter (fun d => d ∈ s) = s := by ext; simp
    simp only [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  have sub := direct A i b.1
  have hc := Finset.card_le_card sub
  calc
    _ = ∑ d : ZMod p, f (b.2 - d) := Finset.sum_congr rfl (fun d _ => e d)
    _ = ∑ d : ZMod p, f d := (Equiv.subLeft b.2).sum_comp f
    _ = _ := by
      simp only [f, Finset.sum_sub_distrib, cnt, Finset.card_sdiff_of_subset sub, q]
      omega

theorem good_of_qdual {W : Type} [Fintype W] (π : W → I × ZMod p)
    (hπ : Function.Surjective π) (y : I → ℤ) (hy : ∀ i, 0 ≤ y i)
    (hp : ∃ i, 0 < y i) (hd : ∀ j, (∑ i, y i * q A i j) ≤ 0) :
    ∃ a : W, (firstNeighbors (fun u v => rel A (π u) (π v)) a).card ≤
      (secondNeighbors (fun u v => rel A (π u) (π v)) a).card := by
  classical
  refine Problem.good_of_blowup_dual h hπ (fun b => y b.1) (fun b => hy b.1) ?_ ?_
  · obtain ⟨i, hi⟩ := hp
    exact ⟨(i,0),hi⟩
  · intro j
    simpa only [Fintype.sum_prod_type, ← Finset.mul_sum, column_layer A h] using hd j.1

end

theorem two_dual {p : ℕ} [Fact p.Prime] (A : Off Bool p) (h : IsOriented (rel A)) :
    ∃ y : Bool → ℤ, (∀ i, 0 ≤ y i) ∧ (∃ i, 0 < y i) ∧
      ∀ j, (∑ i, y i * q A i j) ≤ 0 := by
  classical
  have one (i j : Bool) (cover : ∀ k : Bool, k = i ∨ k = j) (hij : q A i j ≤ 0) :
      ∃ y : Bool → ℤ, (∀ k, 0 ≤ y k) ∧ (∃ k, 0 < y k) ∧
        ∀ k, (∑ l, y l * q A l k) ≤ 0 := by
    refine ⟨fun l => if i = l then 1 else 0, ?_, ⟨i, by simp⟩, ?_⟩
    · intro l
      by_cases hl : i = l <;> simp [hl]
    · intro k
      have hs : q A i i ≤ 0 := by
        have hb := self_bound A h i
        unfold q
        omega
      have hk : q A i k ≤ 0 := by
        rcases cover k with e | e
        · simpa only [e] using hs
        · simpa only [e] using hij
      simpa [ite_mul] using hk
  by_cases hx : (A false true).card ≤ max (A false false).card (A true true).card
  · by_cases hxy : (A false true).card ≤ (A true false).card
    · exact one false true (by decide) (small A h hxy hx)
    · apply one true false (by decide)
      apply small A h <;> omega
  · by_cases hy : (A true false).card ≤ max (A false false).card (A true true).card
    · apply one true false (by decide)
      apply small A h <;> omega
    · refine ⟨fun _ => 1, fun _ => (show (0 : ℤ) ≤ 1 by decide),
        ⟨false, (show (0 : ℤ) < 1 by decide)⟩, ?_⟩
      intro j
      cases j
      · have hb := large A h (i := false) (j := true) (by omega) (by omega)
        simpa [Fintype.sum_bool, add_comm] using hb
      · have hb := large A h (i := true) (j := false) (by omega) (by omega)
        simpa [Fintype.sum_bool, add_comm] using hb

theorem two_orbit_blowups {p : ℕ} [Fact p.Prime] (A : Off Bool p) (h : IsOriented (rel A))
    {W : Type} [Fintype W] (π : W → Bool × ZMod p) (hπ : Function.Surjective π) :
    ∃ a : W, (firstNeighbors (fun u v => rel A (π u) (π v)) a).card ≤
      (secondNeighbors (fun u v => rel A (π u) (π v)) a).card := by
  obtain ⟨y, hy, hp, hd⟩ := two_dual A h
  exact good_of_qdual A h π hπ y hy hp hd

end OrbitGap



end Problem
