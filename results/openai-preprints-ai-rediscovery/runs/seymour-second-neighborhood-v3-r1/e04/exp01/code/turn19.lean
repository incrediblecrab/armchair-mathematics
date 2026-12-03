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

namespace TwoPrivatePools

variable {V : Type} [DecidableEq V]

def mass (K : Finset V) (x : V → ℚ) : ℚ := ∑ i ∈ K, x i

def head (u i : V) : ℚ := if i = u then 1 else 0

-- The two private-target sets are A ∪ C and B ∪ C, where A,B,C
-- are pairwise disjoint. The same mass in C counts in both totals.
def region (A B C : Finset V) (u : V) (z : V → ℚ) (s t : ℚ) : Prop :=
  (∀ i, head u i ≤ z i) ∧ 0 ≤ s ∧ 0 ≤ t ∧
  s ≤ mass A z + mass C z ∧ t ≤ mass B z + mass C z ∧
  s - t ≤ mass A z ∧ t - s ≤ mass B z

private theorem unit_share {m c : ℚ} (hm : 0 ≤ m) (hmc : m ≤ c) :
    0 ≤ m/c ∧ m/c ≤ 1 ∧ (m/c)*c = m := by
  by_cases hc : c = 0
  · have hz : m = 0 := by linarith
    simp [hz, hc]
  · have hp : 0 < c := lt_of_le_of_ne (hm.trans hmc) (Ne.symm hc)
    exact ⟨div_nonneg hm hp.le, (div_le_iff₀ hp).mpr (by simpa using hmc),
      div_mul_cancel₀ _ hc⟩

theorem projection (A B C : Finset V) (u : V)
    (huA : u ∉ A) (huB : u ∉ B) (huC : u ∉ C)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dBC : Disjoint B C)
    (z : V → ℚ) (s t : ℚ) :
    (∃ x : V → ℚ, x u = 1 ∧ (∀ i, 0 ≤ x i ∧ x i ≤ z i) ∧
      mass A x + mass C x = s ∧ mass B x + mass C x = t) ↔
      region A B C u z s t := by
  classical
  constructor
  · rintro ⟨x, hxu, hx, hs, ht⟩
    have pos (K : Finset V) : 0 ≤ mass K x :=
      Finset.sum_nonneg fun i _ => (hx i).1
    have cap (K : Finset V) : mass K x ≤ mass K z :=
      Finset.sum_le_sum fun i _ => (hx i).2
    refine ⟨?_, by linarith [pos A, pos C], by linarith [pos B, pos C],
      by linarith [cap A, cap C], by linarith [cap B, cap C],
      by linarith [cap A, pos B], by linarith [cap B, pos A]⟩
    intro i
    by_cases hi : i = u
    · subst i
      simpa [head, hxu] using (hx u).2
    · simpa [head, hi] using (hx i).1.trans (hx i).2
  · rintro ⟨hz, hs, ht, hAC, hBC, hAB, hBA⟩
    have hz0 (i : V) : 0 ≤ z i := by
      have hh : 0 ≤ head u i := by by_cases hi : i = u <;> simp [head, hi]
      exact hh.trans (hz i)
    have pos (K : Finset V) : 0 ≤ mass K z := Finset.sum_nonneg fun i _ => hz0 i
    let p := max 0 (max (s - mass A z) (t - mass B z))
    have p0 : 0 ≤ p := le_max_left _ _
    have pa : s - mass A z ≤ p := (le_max_left _ _).trans (le_max_right _ _)
    have pb : t - mass B z ≤ p := (le_max_right _ _).trans (le_max_right _ _)
    have up (r : ℚ) (hr : 0 ≤ r) (ha : s - mass A z ≤ r)
        (hb : t - mass B z ≤ r) : p ≤ r := max_le hr (max_le ha hb)
    have pc : p ≤ mass C z := up _ (pos C) (by linarith) (by linarith)
    have ps : p ≤ s := up _ hs (by linarith [pos A]) (by linarith)
    have pt : p ≤ t := up _ ht (by linarith) (by linarith [pos B])
    obtain ⟨a0, a1, ae⟩ := unit_share (sub_nonneg.mpr ps)
      (show s - p ≤ mass A z by linarith)
    obtain ⟨b0, b1, be⟩ := unit_share (sub_nonneg.mpr pt)
      (show t - p ≤ mass B z by linarith)
    obtain ⟨c0, c1, ce⟩ := unit_share p0 pc
    let x (i : V) := if i ∈ A then ((s-p)/mass A z)*z i else
      if i ∈ B then ((t-p)/mass B z)*z i else
      if i ∈ C then (p/mass C z)*z i else head u i
    have onA (i : V) (hi : i ∈ A) : x i = ((s-p)/mass A z)*z i := by
      simp [x, hi]
    have onB (i : V) (hi : i ∈ B) : x i = ((t-p)/mass B z)*z i := by
      have ha : i ∉ A := fun h => Finset.disjoint_left.mp dAB h hi
      simp [x, ha, hi]
    have onC (i : V) (hi : i ∈ C) : x i = (p/mass C z)*z i := by
      have ha : i ∉ A := fun h => Finset.disjoint_left.mp dAC h hi
      have hb : i ∉ B := fun h => Finset.disjoint_left.mp dBC h hi
      simp [x, ha, hb, hi]
    have scaled (K : Finset V) (q : ℚ) (hq : ∀ i ∈ K, x i = q*z i) :
        mass K x = q*mass K z := by
      simp only [mass, Finset.mul_sum]
      exact Finset.sum_congr rfl hq
    have fit (i : V) {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
        0 ≤ q*z i ∧ q*z i ≤ z i :=
      ⟨mul_nonneg hq0 (hz0 i), by simpa using mul_le_mul_of_nonneg_right hq1 (hz0 i)⟩
    refine ⟨x, by simp [x, huA, huB, huC, head], ?_, ?_, ?_⟩
    · intro i
      by_cases ha : i ∈ A
      · rw [onA i ha]; exact fit i a0 a1
      by_cases hb : i ∈ B
      · rw [onB i hb]; exact fit i b0 b1
      by_cases hc : i ∈ C
      · rw [onC i hc]; exact fit i c0 c1
      have eqx : x i = head u i := by simp [x, ha, hb, hc]
      rw [eqx]
      exact ⟨by by_cases hi : i = u <;> simp [head, hi], hz i⟩
    · rw [scaled A _ onA, scaled C _ onC, ae, ce]
      ring
    · rw [scaled B _ onB, scaled C _ onC, be, ce]
      ring

-- For a two-tail cut and β_u = 1, BDβ is the affine function
-- z(s,t) = BDe_u - s B_{·v} - t B_{·w}. Every normalized mixed test
-- can thus be checked on the explicitly described two-dimensional region.
theorem all_tests_iff (A B C : Finset V) (u : V)
    (huA : u ∉ A) (huB : u ∉ B) (huC : u ∉ C)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dBC : Disjoint B C)
    (h b c : V → ℚ) (test : ℚ → ℚ → Prop) :
    let z := fun s t i => h i - s*b i - t*c i
    (∀ x : V → ℚ, x u = 1 →
      (∀ i, 0 ≤ x i ∧ x i ≤ z (mass A x + mass C x) (mass B x + mass C x) i) →
      test (mass A x + mass C x) (mass B x + mass C x)) ↔
    ∀ s t, region A B C u (z s t) s t → test s t := by
  dsimp only
  constructor
  · intro hx s t hr
    obtain ⟨x, hxu, hcap, ha, hb⟩ :=
      (projection A B C u huA huB huC dAB dAC dBC _ s t).mpr hr
    rw [← ha, ← hb] at hcap ⊢
    exact hx x hxu hcap
  · intro ht x hxu hcap
    apply ht
    apply (projection A B C u huA huB huC dAB dAC dBC _ _ _).mp
    exact ⟨x, hxu, hcap, rfl, rfl⟩

end TwoPrivatePools



end Problem
