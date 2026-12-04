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

namespace FractionalSeed

def HasPack {I : Type} (f : (I → Bool) → Bool) (t : ℕ) : Prop :=
  ∃ e : Fin t → I → Bool,
    (∀ j, f (e j) = true) ∧
    ∀ j k i, e j i = true → e k i = true → j = k

def comp {I K : Type} (g : (I → Bool) → Bool) (f : (K → Bool) → Bool)
    (x : I × K → Bool) : Bool := g (fun i => f (fun k => x (i,k)))

theorem pack_le {I : Type} [Fintype I] {f : (I → Bool) → Bool}
    (h0 : f (fun _ => false) = false) {t : ℕ} (ht : HasPack f t) :
    t ≤ blockSensitivity f := by
  classical
  obtain ⟨e, he, hu⟩ := ht
  let B (j : Fin t) := Finset.univ.filter fun i => e j i = true
  have hb (j : Fin t) (i : I) : i ∈ B j ↔ e j i = true := by simp [B]
  have hflip (j : Fin t) : flip (fun _ : I => false) (B j) = e j := by
    funext i
    cases h : e j i <;> simp [flip, hb, h]
  have hne (j : Fin t) : (B j).Nonempty := by
    by_contra hn
    have hz : e j = fun _ => false := by
      funext i
      cases hi : e j i with
      | false => rfl
      | true => exact (hn ⟨i, (hb j i).2 hi⟩).elim
    have hj := he j
    rw [hz, h0] at hj
    cases hj
  have inj : Function.Injective B := by
    intro j k h
    obtain ⟨i,hi⟩ := hne j
    exact hu j k i ((hb j i).mp hi) ((hb k i).mp (h ▸ hi))
  let S := Finset.univ.image B
  have hdis : ∀ A ∈ S, ∀ C ∈ S, A ≠ C → Disjoint A C := by
    intro A hA C hC hAC
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hC
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact hAC (congrArg B (hu j k i ((hb j i).mp hi) ((hb k i).mp hj)))
  have hs : ∀ A ∈ S, A.Nonempty ∧ f (flip (fun _ => false) A) ≠ f (fun _ => false) := by
    intro A hA
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hA
    exact ⟨hne j, by rw [hflip, he, h0]; decide⟩
  have hc : S.card = t := by simp [S, Finset.card_image_of_injective _ inj]
  calc
    t = S.card := hc.symm
    _ ≤ blockSensitivityAt f (fun _ => false) := by
      unfold blockSensitivityAt
      apply Finset.le_sup_of_le (Finset.mem_univ S)
      split_ifs with h
      · exact le_rfl
      · exact (h ⟨hdis, hs⟩).elim
    _ ≤ blockSensitivity f := Finset.le_sup (f := blockSensitivityAt f) (Finset.mem_univ _)

theorem pack_step {I K : Type} {g : (I → Bool) → Bool} {f : (K → Bool) → Bool}
    {b q d t : ℕ} (mask : Fin b → I → Bool) (slot : I → Fin b → Fin q)
    (hg : ∀ j, g (mask j) = true)
    (hslot : ∀ i j k, mask j i = true → mask k i = true → slot i j = slot i k → j = k)
    (h0 : f (fun _ => false) = false) (ht : HasPack f t) (cap : d*q ≤ t) :
    HasPack (comp g f) (b*d) := by
  classical
  obtain ⟨e, he, hu⟩ := ht
  let enc : (Fin d × Fin q) ≃ Fin (d*q) := Fintype.equivOfCardEq (by simp)
  let idx (u : Fin d × Fin q) : Fin t := ⟨(enc u).val, lt_of_lt_of_le (enc u).isLt cap⟩
  have hinj : Function.Injective idx := by
    intro u v h
    apply enc.injective
    apply Fin.ext
    exact congrArg (fun z : Fin t => z.val) h
  let out : Fin (b*d) ≃ (Fin b × Fin d) := Fintype.equivOfCardEq (by simp)
  let z (u : Fin (b*d)) (ik : I × K) :=
    if mask (out u).1 ik.1 = true then e (idx ((out u).2, slot ik.1 (out u).1)) ik.2
    else false
  refine ⟨z, ?_, ?_⟩
  · intro u
    have hr : (fun i => f (fun k => z u (i,k))) = mask (out u).1 := by
      funext i
      cases hm : mask (out u).1 i <;> simp [z, hm, h0, he]
    exact (congrArg g hr).trans (hg _)
  · intro u v ik h₁ h₂
    obtain ⟨i,k⟩ := ik
    have decode (w : Fin (b*d)) (h : z w (i,k) = true) :
        mask (out w).1 i = true ∧ e (idx ((out w).2, slot i (out w).1)) k = true := by
      by_cases hw : mask (out w).1 i = true
      · exact ⟨hw, by simpa [z, hw] using h⟩
      · simp [z, hw] at h
    obtain ⟨mu, eu⟩ := decode u h₁
    obtain ⟨mv, ev⟩ := decode v h₂
    have huv := hinj (hu _ _ k eu ev)
    exact out.injective (Prod.ext (hslot i _ _ mu mv (congrArg Prod.snd huv))
      (congrArg Prod.fst huv))

theorem step_credit {b q : ℕ} (hq : 0 < q) (hb : q < b) (t : ℕ) :
    b*t + q*(b*q) ≤ q*(b*(t/q)) + b*(b*q) := by
  have hdiv := Nat.mod_add_div t q
  have hmod := Nat.mod_lt t hq
  have h₁ := Nat.mul_le_mul_left b (show t ≤ q*(t/q) + q by omega)
  have h₂ := Nat.mul_le_mul_right (b*q) (Nat.succ_le_of_lt hb)
  nlinarith only [h₁, h₂]

end FractionalSeed



end Problem
