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

namespace PrivateMass

variable {V : Type} [DecidableEq V]

def base (u i : V) : ℚ := if i = u then 1 else 0

def possible (K : Finset V) (u : V) (h b : V → ℚ) (s : ℚ) : Prop :=
  ∃ β : V → ℚ, (∀ i, 0 ≤ β i) ∧ β u = 1 ∧
    (∑ i ∈ K, β i) = s ∧ ∀ i, β i ≤ h i - b i * s

-- K is the dirty row's private set. For β_u = 1, BDβ = h - s b,
-- where h = BDe_u, b = B_{·w}, and s is the total private mass.
theorem projection (K : Finset V) (u : V) (hu : u ∉ K) (h b : V → ℚ) (s : ℚ) :
    possible K u h b s ↔ 0 ≤ s ∧
      (∀ i, base u i ≤ h i - b i*s) ∧
      (1 + ∑ i ∈ K, b i)*s ≤ ∑ i ∈ K, h i := by
  classical
  let c (i : V) := h i - b i*s
  have sc : (∑ i ∈ K, c i) = (∑ i ∈ K, h i) - (∑ i ∈ K, b i)*s := by
    simp [c, Finset.sum_sub_distrib, Finset.sum_mul]
  have base0 (i : V) : 0 ≤ base u i := by by_cases hi : i = u <;> simp [base, hi]
  constructor
  · rintro ⟨β, hβ, hβu, hs, hb⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hs]
      exact Finset.sum_nonneg fun i _ => hβ i
    · intro i
      by_cases hi : i = u
      · subst i
        simpa [base, hβu] using hb u
      · simpa [base, hi] using (hβ i).trans (hb i)
    · have hle : (∑ i ∈ K, β i) ≤ ∑ i ∈ K, c i :=
        Finset.sum_le_sum fun i _ => hb i
      rw [hs, sc] at hle
      linarith
  · rintro ⟨hs, hc, hpool⟩
    let S := ∑ i ∈ K, c i
    have hsS : s ≤ S := by dsimp [S]; rw [sc]; linarith
    have hS0 := hs.trans hsS
    let t := s / S
    have ht0 : 0 ≤ t := div_nonneg hs hS0
    have ht1 : t ≤ 1 := by
      by_cases hz : S = 0
      · simp [t, hz]
      · apply (div_le_iff₀ (lt_of_le_of_ne hS0 (Ne.symm hz))).mpr
        simpa using hsS
    have hts : t*S = s := by
      by_cases hz : S = 0
      · have hsz : s = 0 := le_antisymm (hz ▸ hsS) hs
        simp [t, hz, hsz]
      · exact div_mul_cancel₀ s hz
    let β (i : V) := if i ∈ K then t*c i else base u i
    have cn (i : V) : 0 ≤ c i := (base0 i).trans (hc i)
    refine ⟨β, ?_, by simp [β, hu, base], ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ K
      · simpa [β, hi] using mul_nonneg ht0 (cn i)
      · simpa [β, hi] using base0 i
    · calc
        (∑ i ∈ K, β i) = ∑ i ∈ K, t*c i :=
          Finset.sum_congr rfl fun i hi => by simp [β, hi]
        _ = t*S := by simp [S, Finset.mul_sum]
        _ = s := hts
    · intro i
      by_cases hi : i ∈ K
      · simpa [β, hi, c] using mul_le_mul_of_nonneg_right ht1 (cn i)
      · simpa [β, hi] using hc i

theorem exact_endpoint [Fintype V] (K : Finset V) (u : V) (hu : u ∉ K)
    (h b : V → ℚ) (hb : ∀ i, 0 ≤ b i) (hh : ∀ i, base u i ≤ h i) :
    ∃ R : ℚ, 0 ≤ R ∧ possible K u h b R ∧
      ∀ s, possible K u h b s ↔ 0 ≤ s ∧ s ≤ R := by
  classical
  let den := 1 + ∑ i ∈ K, b i
  have hd : 0 < den := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => hb i)
  let pool := (∑ i ∈ K, h i) / den
  let bound (i : V) := (h i - base u i) / b i
  let J := Finset.univ.filter (fun i => 0 < b i)
  let L := insert pool (J.image bound)
  have hpL : pool ∈ L := Finset.mem_insert_self _ _
  have hn : L.Nonempty := ⟨pool, hpL⟩
  let R := L.min' hn
  have hmin (x : ℚ) (hx : x ∈ L) : R ≤ x := L.min'_le x hx
  have iffR (s : ℚ) : possible K u h b s ↔ 0 ≤ s ∧ s ≤ R := by
    rw [projection K u hu]
    constructor
    · rintro ⟨hs, hc, ht⟩
      refine ⟨hs, ?_⟩
      have all (x : ℚ) (hx : x ∈ L) : s ≤ x := by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (le_div_iff₀ hd).mpr (by simpa [den, mul_comm] using ht)
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          apply (le_div_iff₀ (Finset.mem_filter.mp hi).2).mpr
          linarith [hc i]
      exact all R (L.min'_mem hn)
    · rintro ⟨hs, hR⟩
      refine ⟨hs, ?_, ?_⟩
      · intro i
        by_cases hi : 0 < b i
        · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          have hle := hR.trans (hmin _ (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem bound hiJ)))
          have ht := (le_div_iff₀ hi).mp hle
          linarith
        · have hz := le_antisymm (le_of_not_gt hi) (hb i)
          simpa [hz] using hh i
      · have ht := (le_div_iff₀ hd).mp (hR.trans (hmin _ hpL))
        simpa [den, mul_comm] using ht
  have hzero : possible K u h b 0 := (projection K u hu h b 0).mpr
    ⟨le_rfl, fun i => by simpa using hh i, by
      simp only [mul_zero]
      exact Finset.sum_nonneg fun i _ =>
        (show 0 ≤ base u i by by_cases hi : i = u <;> simp [base, hi]).trans (hh i)⟩
  have hR0 := ((iffR 0).mp hzero).2
  exact ⟨R, hR0, (iffR R).mpr ⟨hR0, le_rfl⟩, iffR⟩

end PrivateMass



end Problem
