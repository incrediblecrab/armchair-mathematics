```lean
namespace NeutralPortSearch

open Matrix
open _root_.Problem.Problem (signedNeighbor notP_of_weighted_gap)

noncomputable def port {V : Type} (r : V → V → Prop) (S : Finset V) (i : V) : ℤ := by
  classical
  exact if i ∈ S then 1 else if ∃ k ∈ S, r i k then -1 else 0

def attach {V : Type} (r : V → V → Prop) (I O : Finset V) :
    Option V → Option V → Prop
  | none, none => False
  | some i, none => i ∈ I
  | none, some j => j ∈ O
  | some i, some j => r i j

noncomputable def spread {V : Type} [Fintype V] (r : V → V → Prop) (p : V → ℤ) :
    Matrix V V ℤ := fun i j => signedNeighbor r i j + p i

private theorem self_not_second {W : Type} [Fintype W] (s : W → W → Prop) (a : W) :
    a ∉ secondNeighbors s a := by
  classical
  intro h
  simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1 rfl

theorem notP_of_separated_ports {V : Type} [Fintype V] [DecidableEq V]
    (r : V → V → Prop) (hr : IsOriented r) (x p : V → ℤ)
    (hx : ∀ i, 0 < x i) (hp : ∀ i, 0 < p i)
    (hbase : ∀ i, 0 ≤ ∑ j, signedNeighbor r i j * x j)
    (I O : Finset V)
    (hin : 0 < (spread r p).det * (∑ i, ((spread r p).adjugate *ᵥ port r I) i))
    (hout : 0 < ∑ j, port (fun a b => r b a) O j * x j)
    (hrect : ∀ i ∈ I, ∀ j ∈ O, r i j ∨ ∃ k, r i k ∧ r k j) :
    ¬ P := by
  classical
  let R := attach r I O
  let b := port r I
  let c := port (fun a b => r b a) O
  let D := spread r p
  change 0 < D.det * (∑ i, (D.adjugate *ᵥ b) i) at hin
  change 0 < ∑ j, c j * x j at hout
  have dis (i : V) (hi : i ∈ I) (ho : i ∈ O) : False := by
    rcases hrect i hi i ho with h | ⟨k, h, h'⟩
    · exact hr.loopless i h
    · exact hr.asymmetric h h'
  have hR : IsOriented R := by
    constructor
    · intro a
      cases a with
      | none => exact fun h => h
      | some i => exact hr.loopless i
    · intro a t hat hta
      cases a with
      | none =>
        cases t with
        | none => exact hat
        | some j => exact dis j hta hat
      | some i =>
        cases t with
        | none => exact dis i hat hta
        | some j => exact hr.asymmetric (show r i j from hat) hta
  have fstOld (i j : V) :
      some j ∈ firstNeighbors R (some i) ↔ j ∈ firstNeighbors r i := by
    simp [firstNeighbors, R, attach]
  have sndOld (i j : V) :
      some j ∈ secondNeighbors R (some i) ↔ j ∈ secondNeighbors r i := by
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hn, k, hk, hj⟩
      refine ⟨fun e => hne (congrArg some e), hn, ?_⟩
      cases k with
      | none => exact (hrect i hk j hj).resolve_left hn
      | some k => exact ⟨k, hk, hj⟩
    · rintro ⟨hne, hn, k, hk, hj⟩
      exact ⟨fun e => hne (Option.some.inj e), hn, some k, hk, hj⟩
  have oldEntry (i j : V) :
      signedNeighbor R (some i) (some j) = signedNeighbor r i j := by
    by_cases hf : j ∈ firstNeighbors r i <;>
      by_cases hs : j ∈ secondNeighbors r i <;>
      simp only [signedNeighbor, fstOld, sndOld, hf, hs, ite_true, ite_false]
  have inEntry (i : V) : signedNeighbor R (some i) none = b i := by
    have paths : (∃ k, R (some i) k ∧ R k none) ↔ ∃ k ∈ I, r i k := by
      constructor
      · rintro ⟨k, hk, hj⟩
        cases k with
        | none => exact False.elim hj
        | some k => exact ⟨k, hj, hk⟩
      · rintro ⟨k, hk, hik⟩
        exact ⟨some k, hik, hk⟩
    simp only [signedNeighbor, firstNeighbors, secondNeighbors, Finset.mem_filter,
      Finset.mem_univ, true_and, paths]
    by_cases hi : i ∈ I <;> by_cases h : ∃ k ∈ I, r i k <;>
      simp [R, attach, b, port, hi, h]
  have outEntry (j : V) : signedNeighbor R none (some j) = c j := by
    have paths : (∃ k, R none k ∧ R k (some j)) ↔ ∃ k ∈ O, r k j := by
      constructor
      · rintro ⟨k, hk, hj⟩
        cases k with
        | none => exact False.elim hk
        | some k => exact ⟨k, hk, hj⟩
      · rintro ⟨k, hk, hkj⟩
        exact ⟨some k, hk, hkj⟩
    simp only [signedNeighbor, firstNeighbors, secondNeighbors, Finset.mem_filter,
      Finset.mem_univ, true_and, paths]
    by_cases hj : j ∈ O <;> by_cases h : ∃ k ∈ O, r k j <;>
      simp [R, attach, c, port, hj, h]
  have zeroEntry : signedNeighbor R none none = 0 := by
    have hf : none ∉ firstNeighbors R none := by
      intro h
      unfold firstNeighbors at h
      exact hR.loopless none (Finset.mem_filter.mp h).2
    simp [signedNeighbor, hf, self_not_second R none]

  let n := D.det * D.det
  let z (i : V) := D.det * (D.adjugate *ᵥ b) i
  have hd : D.det ≠ 0 := by
    intro h
    simp [h] at hin
  have hn : 0 < n := by
    rcases lt_or_gt_of_ne hd with h | h
    · exact mul_pos_of_neg_of_neg h h
    · exact mul_pos h h
  have hz : 0 < ∑ j, z j := by
    change 0 < ∑ j, D.det * (D.adjugate *ᵥ b) j
    rw [← Finset.mul_sum]
    exact hin
  have adj : D *ᵥ (D.adjugate *ᵥ b) = D.det • b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have repair (i : V) :
      (∑ j, signedNeighbor r i j * z j) + p i * (∑ j, z j) = n * b i := by
    calc
      _ = ∑ j, (signedNeighbor r i j + p i) * z j := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      _ = D.det * (D *ᵥ (D.adjugate *ᵥ b)) i := by
        change (∑ j, D i j * (D.det * (D.adjugate *ᵥ b) j)) =
          D.det * (∑ j, D i j * (D.adjugate *ᵥ b) j)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      _ = n * b i := by
        rw [adj]
        change D.det * (D.det * b i) = (D.det * D.det) * b i
        ring

  let loss := ∑ j, c j * z j
  let L : ℤ := 1 + (∑ j, |z j|) + |loss|
  have habs : 0 ≤ ∑ j, |z j| := Finset.sum_nonneg fun j _ => abs_nonneg (z j)
  have hL : 0 < L := by
    dsimp only [L]
    linarith only [habs, abs_nonneg loss]
  have scale (t : ℤ) (ht : 0 < t) : L ≤ L * t := by
    have h1 : 1 ≤ t := by omega
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hL.le
  have wpos (j : V) : 0 < L * x j - z j := by
    have hs : |z j| ≤ ∑ i, |z i| :=
      Finset.single_le_sum (s := Finset.univ) (fun i _ => abs_nonneg (z i))
        (Finset.mem_univ j)
    have hlt : z j < L := by
      dsimp only [L]
      linarith only [hs, le_abs_self (z j), abs_nonneg loss]
    exact sub_pos.mpr (hlt.trans_le (scale _ (hx j)))
  have exitPos : 0 < L * (∑ j, c j * x j) - (∑ j, c j * z j) := by
    have hlt : loss < L := by
      dsimp only [L]
      linarith only [habs, le_abs_self loss]
    exact sub_pos.mpr (hlt.trans_le (scale _ hout))
  let w : Option V → ℤ
    | none => n
    | some j => L * x j - z j
  have hw (a : Option V) : 0 < w a := by
    cases a with
    | none => exact hn
    | some i => exact wpos i
  have expand (f : V → ℤ) : (∑ j, f j * (L * x j - z j)) =
      L * (∑ j, f j * x j) - (∑ j, f j * z j) := by
    calc
      _ = ∑ j, (L * (f j * x j) - f j * z j) :=
        Finset.sum_congr rfl (fun j _ => by ring)
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have gap (a : Option V) : 0 < ∑ t, signedNeighbor R a t * w t := by
    cases a with
    | none =>
      simpa only [Fintype.sum_option, zeroEntry, outEntry, w, zero_mul,
        zero_add, add_zero, expand] using exitPos
    | some i =>
      simp only [Fintype.sum_option, inEntry, oldEntry, w, expand]
      nlinarith only [repair i, mul_nonneg hL.le (hbase i), mul_pos (hp i) hz]

  let X (a : Option V) := (w a).toNat
  have castX (a : Option V) : (X a : ℤ) = w a := Int.toNat_of_nonneg (hw a).le
  apply notP_of_weighted_gap hR X
  · intro a
    have he := castX a
    have h := hw a
    omega
  · intro a
    have ind (s : Finset (Option V)) :
        (∑ j : Option V, (if j ∈ s then (1 : ℤ) else 0) * w j) = s.sum w := by
      have hf : Finset.univ.filter (fun j => j ∈ s) = s := by ext j; simp
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hf]
    have row : (∑ j, signedNeighbor R a j * w j) =
        (firstNeighbors R a).sum w - (secondNeighbors R a).sum w := by
      calc
        _ = ∑ j : Option V,
              ((if j ∈ firstNeighbors R a then (1 : ℤ) else 0) * w j -
               (if j ∈ secondNeighbors R a then (1 : ℤ) else 0) * w j) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            by_cases hf : j ∈ firstNeighbors R a <;>
              by_cases hs : j ∈ secondNeighbors R a <;>
              simp only [signedNeighbor, sub_mul, hf, hs, ite_true, ite_false]
        _ = _ := by
            rw [Finset.sum_sub_distrib, ind (firstNeighbors R a), ind (secondNeighbors R a)]
    have h := gap a
    rw [row] at h
    have hc : (((secondNeighbors R a).sum X : ℕ) : ℤ) <
        (((firstNeighbors R a).sum X : ℕ) : ℤ) := by
      simpa only [Nat.cast_sum, castX] using sub_pos.mp h
    exact_mod_cast hc

end NeutralPortSearch
```
