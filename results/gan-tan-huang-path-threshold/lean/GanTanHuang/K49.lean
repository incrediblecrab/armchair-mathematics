import Mathlib

/-!
# Conjecture 1.7 of Gan, Tan and Huang (arXiv:2611.22824v1) is false: K_{4,9}

Conjecture 1.7 (page 3): let n, d, k be positive integers with k ≤ d < n and G a connected
n-vertex graph. If
  θ₊(G) ≥ ⌊(k-3)/4⌋·(n-1)/d + (1 - ⌊(k-3)/4⌋/d)·(n-1)⌊(k-3)/4⌋/(⌊(k-3)/4⌋ + d(d-1)) + 2,
then G contains a path P_{k+1}. Here θ₊(G) is the number of vertices of degree at least d
(Definition 2.1) and P_m is a path on m vertices (Definition 2.2), i.e. a path of length k.

The floor is taken over ℚ, so for k < 3 it is negative, as in the paper; the real-number
arithmetic is done in ℚ, which is exact for these rational quantities.
-/

open SimpleGraph Finset

namespace K49Check

/-- θ₊(G): the number of vertices of degree at least `d`. -/
def thetaPlus {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => d ≤ G.degree v)).card

/-- The right-hand side of Conjecture 1.7, with `m = ⌊(k-3)/4⌋`. -/
noncomputable def bound17 (n d k : ℕ) : ℚ :=
  let m : ℚ := ((⌊((k : ℚ) - 3) / 4⌋ : ℤ) : ℚ)
  m * (((n : ℚ) - 1) / (d : ℚ))
    + (1 - (1 / (d : ℚ)) * m) * ((((n : ℚ) - 1) * m) / (m + (d : ℚ) * ((d : ℚ) - 1)))
    + 2

/-- Conjecture 1.7 as stated in the paper. -/
def Conjecture17 : Prop :=
  ∀ (n d k : ℕ), 0 < n → 0 < d → 0 < k → k ≤ d → d < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      bound17 n d k ≤ (thetaPlus G d : ℚ) →
      ∃ (u v : Fin n) (p : G.Walk u v), p.IsPath ∧ p.length = k

/-- K_{4,9} on `Fin 13`: vertices `0..3` on one side, `4..12` on the other. -/
def K49 : SimpleGraph (Fin 13) where
  Adj i j := (i.val < 4 ∧ 4 ≤ j.val) ∨ (j.val < 4 ∧ 4 ≤ i.val)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> omega⟩

instance : DecidableRel K49.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val < 4 ∧ 4 ≤ j.val) ∨ (j.val < 4 ∧ 4 ≤ i.val)))

theorem K49_connected : K49.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨0, by norm_num⟩, fun w => ?_⟩
  by_cases hw : w.val < 4
  · have h1 : K49.Adj ⟨0, by norm_num⟩ ⟨4, by norm_num⟩ := Or.inl ⟨by norm_num, by norm_num⟩
    have h2 : K49.Adj ⟨4, by norm_num⟩ w := Or.inr ⟨hw, by norm_num⟩
    exact h1.reachable.trans h2.reachable
  · have h1 : K49.Adj ⟨0, by norm_num⟩ w := Or.inl ⟨by norm_num, by omega⟩
    exact h1.reachable

theorem theta_K49 : thetaPlus K49 9 = 4 := by
  unfold thetaPlus
  simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  decide +kernel

/-- Along any walk in K_{4,9} the sides alternate, so the support meets the 4-side often. -/
theorem walk_count {u v : Fin 13} (p : K49.Walk u v) :
    p.length + (if u.val < 4 then 1 else 0)
      ≤ 2 * p.support.countP (fun x => decide (x.val < 4)) := by
  induction p with
  | @nil a =>
    rw [Walk.length_nil, Walk.support_nil]
    by_cases ha : a.val < 4
    · rw [if_pos ha, List.countP_cons_of_pos (by simpa using ha)]
      simp
    · rw [if_neg ha]
      omega
  | @cons a b c h p ih =>
    have hab : (a.val < 4 ∧ 4 ≤ b.val) ∨ (b.val < 4 ∧ 4 ≤ a.val) := h
    rw [Walk.length_cons, Walk.support_cons]
    by_cases ha : a.val < 4
    · rw [if_pos ha, List.countP_cons_of_pos (by simpa using ha)]
      have hb : ¬ b.val < 4 := by omega
      rw [if_neg hb] at ih
      omega
    · rw [if_neg ha, List.countP_cons_of_neg (by simpa using ha)]
      have hb : b.val < 4 := by omega
      rw [if_pos hb] at ih
      omega

theorem count_le (l : List (Fin 13)) (hl : l.Nodup) :
    l.countP (fun x => decide (x.val < 4)) ≤ 4 := by
  rw [List.countP_eq_length_filter]
  have hnd := hl.filter (fun x : Fin 13 => decide (x.val < 4))
  rw [← List.toFinset_card_of_nodup hnd]
  calc (List.filter (fun x : Fin 13 => decide (x.val < 4)) l).toFinset.card
      ≤ (Finset.univ.filter (fun x : Fin 13 => x.val < 4)).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx.2
    _ = 4 := by decide

theorem K49_no_long_path {u v : Fin 13} (p : K49.Walk u v) (hp : p.IsPath) : p.length ≠ 9 := by
  intro hlen
  have h1 := walk_count p
  have h2 := count_le p.support hp.support_nodup
  split_ifs at h1 <;> omega

theorem bound_K49 : bound17 13 9 9 ≤ 4 := by
  have hm : ⌊((9 : ℚ) - 3) / 4⌋ = 1 := by
    rw [Int.floor_eq_iff]; norm_num
  simp only [bound17, Nat.cast_ofNat, hm]
  norm_num

/-- K_{4,9} with n = 13, d = k = 9 refutes Conjecture 1.7. -/
theorem not_conjecture17 : ¬ Conjecture17 := by
  intro h
  obtain ⟨u, v, p, hp, hlen⟩ :=
    h 13 9 9 (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) K49 K49_connected
      (by rw [theta_K49]; exact_mod_cast bound_K49)
  exact K49_no_long_path p hp hlen

end K49Check

#print axioms K49Check.not_conjecture17
