import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


-- from e01/library/l00
open scoped Classical

namespace Problem.CubeSAT

theorem flip_erase {I : Type} (x : I → Bool) (B : Finset I) {i : I}
    (hi : i ∈ B) : flip (flip x B) {i} = flip x (B.erase i) := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, h]

theorem minimal_block_size {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (B : Finset I)
    (hb : f (flip x B) ≠ f x)
    (hm : ∀ A ⊂ B, f (flip x A) = f x) : B.card ≤ sensitivity f := by
  classical
  calc
    B.card ≤ sensitivityAt f (flip x B) := by
      unfold sensitivityAt
      apply Finset.card_le_card
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [flip_erase x B hi, hm _ (Finset.erase_ssubset hi)]
      exact Ne.symm hb
    _ ≤ sensitivity f :=
      Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)

end Problem.CubeSAT

-- from e01/library/l01
namespace Problem.CubeSAT

def edgeMask {w : Nat} (t : BitVec w) (h : Nat) : BitVec w :=
  let lo := BitVec.ofNat w ((2^w - 1) / (2^h + 1))
  t ^^^ (((t &&& lo) <<< h) ||| ((t >>> h) &&& lo))

def noThird {w : Nat} (one two : BitVec w) : List (BitVec w) → Prop
  | [] => True
  | e :: es => (two &&& e) = 0 ∧ noThird (one ||| e) (two ||| (one &&& e)) es

def admissible {w : Nat} (t : BitVec w) (strides : List Nat) : Prop :=
  noThird 0 0 (strides.map (edgeMask t))

theorem sat_three : ∃ t : BitVec 64,
    t.getLsbD 0 = false ∧ t.getLsbD 3 = true ∧
    t.getLsbD 12 = true ∧ t.getLsbD 48 = true ∧
    admissible t [1,2,4,8,16,32] := by
  refine ⟨0x11dd11ddbb88bb88, ?_⟩
  simp only [admissible, List.map, noThird, edgeMask]
  decide

end Problem.CubeSAT

-- from e03/library/l00
namespace Problem.SaturatedBase

open scoped BigOperators

noncomputable def countOn {I : Type} (D : Finset I) (r : Finset I → Prop) : ℕ := by
  classical
  exact (D.powerset.filter r).card

theorem sheet_budget {I J : Type} (D : Finset I) (E : Finset J)
    (p q : J → Finset I → Prop)
    (mass : ∀ k ∈ E, 2^D.card ≤ 2 * (countOn D (p k) + countOn D (q k)))
    (budget : ∀ A ⊆ D,
      (E.filter fun k => p k A).card + (E.filter fun k => q k A).card ≤ 10) :
    E.card ≤ 20 := by
  classical
  have exchange (r : J → Finset I → Prop) :
      (∑ k ∈ E, countOn D (r k)) =
        ∑ A ∈ D.powerset, (E.filter fun k => r k A).card := by
    simp only [countOn, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have lb := Finset.sum_le_sum mass
  rw [← Finset.mul_sum, Finset.sum_add_distrib, exchange p, exchange q,
    ← Finset.sum_add_distrib] at lb
  have ub := Finset.sum_le_sum (s := D.powerset)
    (fun A hA => budget A (Finset.mem_powerset.mp hA))
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_powerset] at lb ub
  by_contra! h
  have bad := Nat.mul_lt_mul_of_pos_right h (show 0 < 2 ^ D.card by positivity)
  omega

end Problem.SaturatedBase

namespace WidthReduction

noncomputable def bits {I : Type} (S : Finset I) : I → Bool :=
  fun i => decide (i ∈ S)

def MinRow {I : Type} (g : (I → Bool) → Bool) (S : Finset I) : Prop :=
  ∀ T ⊆ S, g (bits T) = decide (T = S)

def WidthBound (C a : ℕ) : Prop :=
  ∀ {I H : Type} [Fintype I] (g : (I → Bool) → Bool)
    (E : Finset H) (A : H → Finset I) (d L : ℕ),
    g (bits ∅) = false → d ≤ 2^L →
    (∀ i ∈ E, (A i).Nonempty) →
    (∀ i ∈ E, ∀ j ∈ E, i ≠ j → Disjoint (A i) (A j)) →
    (∀ i ∈ E, MinRow g (A i)) → (∀ i ∈ E, (A i).card = d) →
    E.card ≤ C * sensitivity g ^ 2 * (1+L)^a

noncomputable def profile {b k : ℕ} (w : Fin k → Fin b) (i : Fin b) : Fin (k+1) :=
  ⟨(Finset.univ.filter fun j => w j = i).card, by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun j => w j = i) (Finset.univ : Finset (Fin k)))
    simpa using Nat.lt_succ_of_le h⟩

theorem product_profile {b k : ℕ} (u : Fin b → ℕ) (w : Fin k → Fin b) :
    (∏ j, u (w j)) = ∏ i, u i ^ (profile w i).val := by
  classical
  calc
    (∏ j, u (w j)) = ∏ j, ∏ i : Fin b, if w j = i then u i else 1 := by simp
    _ = ∏ i : Fin b, ∏ j : Fin k, if w j = i then u i else 1 := Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.prod_filter]
      simp [profile]

theorem common_width {b k : ℕ} (u : Fin b → ℕ) :
    ∃ (d : ℕ) (W : Finset (Fin k → Fin b)),
      b^k ≤ W.card * (k+1)^b ∧ ∀ w ∈ W, (∏ j, u (w j)) = d := by
  classical
  let fiber (p : Fin b → Fin (k+1)) :=
    (Finset.univ : Finset (Fin k → Fin b)).filter fun w => profile w = p
  let mass (p : Fin b → Fin (k+1)) := (fiber p).card
  have total : (∑ p, mass p) = b^k := by
    simp only [mass, fiber, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin b → Fin (k+1))) mass Finset.univ_nonempty
  refine ⟨∏ i, u i ^ (p i).val, fiber p, ?_, ?_⟩
  · have h := Finset.sum_le_sum hp
    rw [total] at h
    simpa [mass, Nat.mul_comm] using h
  · intro w hw
    have e : profile w = p := (Finset.mem_filter.mp hw).2
    rw [product_profile, e]

open Filter in
theorem growth {b q H e : ℕ} (h : ∀ k : ℕ, b^(k+1) ≤ H * q^(k+1) * (k+2)^e) :
    b ≤ q := by
  by_contra! hqb
  have hb : 0 < b := by omega
  by_cases hq : q = 0
  · have := h 0
    simp [hq] at this
    omega
  have qrpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hqr : (1 : ℝ) < (b : ℝ) / q := by
    apply (lt_div_iff₀ qrpos).mpr
    simpa using (show (q : ℝ) < b by exact_mod_cast hqb)
  have conv := tendsto_pow_const_div_const_pow_of_one_lt e hqr
  have hp : (0 : ℝ) < (b : ℝ) / q := by linarith
  have bound := conv.eventually (gt_mem_nhds
    (show (0 : ℝ) < 1 / (((H : ℝ) + 1) * (((b : ℝ) / q)^2)) by positivity))
  obtain ⟨k, hk⟩ := eventually_atTop.mp bound
  have hv := hk (k+2) (by omega)
  have hh : (b : ℝ)^(k+1) ≤ H * (q : ℝ)^(k+1) * ((k : ℝ)+2)^e := by
    exact_mod_cast h k
  have hh' : ((b : ℝ)/q)^(k+1) ≤ H * ((k : ℝ)+2)^e := by
    rw [div_pow, div_le_iff₀ (pow_pos qrpos _)]
    linarith
  have hv' : ((k : ℝ)+2)^e * (((H : ℝ)+1) * (((b : ℝ)/q)^2)) <
      ((b : ℝ)/q)^(k+2) := by
    simp only [Nat.cast_add, Nat.cast_ofNat] at hv
    have := (div_lt_div_iff₀ (pow_pos hp (k+2))
      (show 0 < ((H : ℝ)+1) * (((b : ℝ)/q)^2) by positivity)).mp hv
    linarith
  have hv'' : ((k : ℝ)+2)^e * (((H : ℝ)+1) * ((b : ℝ)/q)) <
      ((b : ℝ)/q)^(k+1) := by
    rw [show k+2 = (k+1)+1 by omega, pow_succ] at hv'
    apply (mul_lt_mul_iff_left₀ hp).mp
    calc
      _ = ((k : ℝ)+2)^e * (((H : ℝ)+1) * (((b : ℝ)/q)^2)) := by ring
      _ < _ := hv'
  have large : (H : ℝ) ≤ ((H : ℝ)+1) * ((b : ℝ)/q) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) H) (sub_nonneg.mpr hqr.le)]
  nlinarith [mul_le_mul_of_nonneg_right large
    (show (0 : ℝ) ≤ ((k : ℝ)+2)^e by positivity)]

theorem square_of_width_bound {b s C a D : ℕ} (bound : WidthBound C a)
    (u : Fin b → ℕ) (hu : ∀ i, u i ≤ 2^D)
    (words : ∀ k : ℕ,
      ∃ (J : Type) (inst : Fintype J) (g : (J → Bool) → Bool)
          (A : (Fin (k+1) → Fin b) → Finset J),
        g (bits ∅) = false ∧ @sensitivity J inst g ≤ s^(k+1) ∧
        (∀ w, (A w).Nonempty) ∧ (∀ w v, w ≠ v → Disjoint (A w) (A v)) ∧
        (∀ w, MinRow g (A w)) ∧ (∀ w, (A w).card = ∏ j, u (w j))) :
    b ≤ s^2 := by
  classical
  apply growth (H := C*(D+1)^a) (e := a+b)
  intro k
  obtain ⟨J, inst, g, A, gz, gs, an, ad, am, ac⟩ := words k
  letI : Fintype J := inst
  obtain ⟨d, E, lo, ew⟩ := common_width (k := k+1) u
  by_cases hE : E.Nonempty
  · obtain ⟨w, hw⟩ := hE
    have width : d ≤ 2^(D*(k+1)) := by
      calc
        d = ∏ j, u (w j) := (ew w hw).symm
        _ ≤ ∏ _j : Fin (k+1), 2^D := Finset.prod_le_prod' fun j _ => hu (w j)
        _ = _ := by simp [pow_mul]
    have hi := bound g E A d (D*(k+1)) gz width (fun w _ => an w)
      (fun w _ v _ => ad w v) (fun w _ => am w) (fun w hw => (ac w).trans (ew w hw))
    have hg : sensitivity g ^ 2 ≤ (s^2)^(k+1) := by
      calc
        _ ≤ (s^(k+1))^2 := Nat.pow_le_pow_left gs 2
        _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm (k+1)]
    have hl : 1+D*(k+1) ≤ (D+1)*(k+2) := by nlinarith
    calc
      b^(k+1) ≤ E.card*(k+2)^b := lo
      _ ≤ (C * sensitivity g ^ 2 * (1+D*(k+1))^a)*(k+2)^b :=
        Nat.mul_le_mul_right _ hi
      _ ≤ (C * (s^2)^(k+1) * ((D+1)*(k+2))^a)*(k+2)^b := by gcongr
      _ = _ := by rw [mul_pow, pow_add]; ring
  · have he := Finset.not_nonempty_iff_eq_empty.mp hE
    rw [he, Finset.card_empty, Nat.zero_mul] at lo
    exact lo.trans (Nat.zero_le _)

end WidthReduction



end Problem
