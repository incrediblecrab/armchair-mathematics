import Mathlib

/-!
# Conjecture 1.7 of Gan, Tan and Huang (arXiv:2611.22824v1) fails for k = 4, 5, 6 and every k ≥ 9

Conjecture 1.7 (page 3): let n, d, k be positive integers with k ≤ d < n and G a connected
n-vertex graph. If
  θ₊(G) ≥ ⌊(k-3)/4⌋·(n-1)/d + (1 - ⌊(k-3)/4⌋/d)·(n-1)⌊(k-3)/4⌋/(⌊(k-3)/4⌋ + d(d-1)) + 2,
then G contains a path P_{k+1}. θ₊(G) is the number of vertices of degree at least d
(Definition 2.1); P_m is a path on m vertices (Definition 2.2), i.e. a path of length k.

* k ≥ 9, every d ≥ k: K_{a,d} with a = ⌊(k-1)/2⌋, n = a + d.
* k = 5, 6: K_{2,k} with d = k (θ₊ = 2 = bound).
* k = 4: the double star with centres of degree 4 (n = 8, d = 4; θ₊ = 2 = bound).
k = 7, 8 are refuted on paper (proof.md) but not here.
-/

open SimpleGraph Finset

namespace GanTanHuang17

/-- θ₊(G): the number of vertices of degree at least `d`. -/
def thetaPlus {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => d ≤ G.degree v)).card

/-- The right-hand side of Conjecture 1.7, with `m = ⌊(k-3)/4⌋` (floor over ℚ, so negative for k < 3). -/
noncomputable def bound17 (n d k : ℕ) : ℚ :=
  let m : ℚ := ((⌊((k : ℚ) - 3) / 4⌋ : ℤ) : ℚ)
  m * (((n : ℚ) - 1) / (d : ℚ))
    + (1 - (1 / (d : ℚ)) * m) * ((((n : ℚ) - 1) * m) / (m + (d : ℚ) * ((d : ℚ) - 1)))
    + 2

/-- Conjecture 1.7 for one value of k. -/
def Conjecture17At (k : ℕ) : Prop :=
  ∀ (n d : ℕ), 0 < n → 0 < d → 0 < k → k ≤ d → d < n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      bound17 n d k ≤ (thetaPlus G d : ℚ) →
      ∃ (u v : Fin n) (p : G.Walk u v), p.IsPath ∧ p.length = k

/-- Conjecture 1.7 as stated in the paper (all positive k). -/
def Conjecture17 : Prop := ∀ k : ℕ, Conjecture17At k

/-! ### The floor and the threshold -/

theorem floor_m (k q : ℕ) (h1 : 4 * q + 3 ≤ k) (h2 : k < 4 * q + 7) :
    ⌊((k : ℚ) - 3) / 4⌋ = (q : ℤ) := by
  rw [Int.floor_eq_iff]
  have h1' : 4 * (q : ℚ) + 3 ≤ (k : ℚ) := by exact_mod_cast h1
  have h2' : (k : ℚ) < 4 * (q : ℚ) + 7 := by exact_mod_cast h2
  have e : ((q : ℤ) : ℚ) = (q : ℚ) := Int.cast_natCast q
  rw [e]
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- The threshold with `m`, `d`, `a` as rationals, bounded by `a` from the cleared-denominator
inequality `m d (a + d - 1) ≤ (a - 2)(d² - d + m)`. -/
theorem key (M D A : ℚ) (hD : 0 < D) (hDn : 0 < M + D * (D - 1))
    (hint : M * D * (A + D - 1) ≤ (A - 2) * (D * D - D + M)) :
    M * ((A + D - 1) / D) + (1 - (1 / D) * M) * (((A + D - 1) * M) / (M + D * (D - 1))) + 2
      ≤ A := by
  have hDu : D * D⁻¹ = 1 := mul_inv_cancel₀ hD.ne'
  have hDnv : (M + D * (D - 1)) * (M + D * (D - 1))⁻¹ = 1 := mul_inv_cancel₀ hDn.ne'
  have hvpos : 0 < (M + D * (D - 1))⁻¹ := inv_pos.mpr hDn
  simp only [div_eq_mul_inv, one_mul]
  have hv2 : M * D * (A + D - 1) * (M + D * (D - 1))⁻¹ ≤ A - 2 := by
    have h := mul_le_mul_of_nonneg_right hint hvpos.le
    have e : (A - 2) * (D * D - D + M) * (M + D * (D - 1))⁻¹ = A - 2 := by
      have hr : D * D - D + M = M + D * (D - 1) := by ring
      rw [hr, mul_assoc, hDnv, mul_one]
    linarith [h, e]
  have hid : D * (M + D * (D - 1))⁻¹ - D⁻¹ - (M + D * (D - 1))⁻¹
      + M * D⁻¹ * (M + D * (D - 1))⁻¹ = 0 := by
    linear_combination (-((M + D * (D - 1))⁻¹) * (D - 1)) * hDu + D⁻¹ * hDnv
  have h3 : M * (A + D - 1) * (D * (M + D * (D - 1))⁻¹ - D⁻¹ - (M + D * (D - 1))⁻¹
      + M * D⁻¹ * (M + D * (D - 1))⁻¹) = 0 := by
    rw [hid]; ring
  linarith [hv2, h3]

/-- The threshold for `n = a + d` when `⌊(k-3)/4⌋ = m`, from the integer inequality. -/
theorem bound_le_of (k d a m : ℕ) (hm1 : 4 * m + 3 ≤ k) (hm2 : k < 4 * m + 7) (hd : 2 ≤ d)
    (hint : (m : ℚ) * d * (a + d - 1) ≤ (a - 2) * (d * d - d + m)) :
    bound17 (a + d) d k ≤ (a : ℚ) := by
  have hfl := floor_m k m hm1 hm2
  have hD : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hM : (0 : ℚ) ≤ (m : ℚ) := by positivity
  have hDn : (0 : ℚ) < (m : ℚ) + (d : ℚ) * ((d : ℚ) - 1) := by nlinarith
  have hk := key (m : ℚ) (d : ℚ) (a : ℚ) (by linarith) hDn hint
  unfold bound17
  simp only [hfl, Int.cast_natCast, Nat.cast_add]
  exact hk

/-! ### Complete bipartite graphs -/

/-- K_{a,d} on `Fin (a + d)`: vertices with value `< a` on one side, the rest on the other. -/
def Kad (a d : ℕ) : SimpleGraph (Fin (a + d)) where
  Adj i j := ((i : ℕ) < a ∧ a ≤ (j : ℕ)) ∨ ((j : ℕ) < a ∧ a ≤ (i : ℕ))
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> omega⟩

instance (a d : ℕ) : DecidableRel (Kad a d).Adj := fun i j =>
  inferInstanceAs (Decidable (((i : ℕ) < a ∧ a ≤ (j : ℕ)) ∨ ((j : ℕ) < a ∧ a ≤ (i : ℕ))))

theorem Kad_adj (a d : ℕ) (i j : Fin (a + d)) :
    (Kad a d).Adj i j ↔ (((i : ℕ) < a ∧ a ≤ (j : ℕ)) ∨ ((j : ℕ) < a ∧ a ≤ (i : ℕ))) := Iff.rfl

theorem card_lt (a d : ℕ) : #{i : Fin (a + d) | (i : ℕ) < a} = a := by
  rw [Fin.card_filter_val_lt, min_eq_right (Nat.le_add_right a d)]

theorem card_ge (a d : ℕ) : #{i : Fin (a + d) | ¬ (i : ℕ) < a} = d := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (a + d))))
    (fun i : Fin (a + d) => (i : ℕ) < a)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [card_lt] at h
  omega

theorem degree_low (a d : ℕ) (i : Fin (a + d)) (hi : (i : ℕ) < a) : (Kad a d).degree i = d := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have hf : ({w | (Kad a d).Adj i w} : Finset (Fin (a + d)))
      = ({w | ¬ (w : ℕ) < a} : Finset (Fin (a + d))) := by
    apply Finset.filter_congr
    intro j _
    rw [Kad_adj]
    constructor
    · intro h; omega
    · intro h; omega
  rw [hf, card_ge]

theorem degree_high (a d : ℕ) (i : Fin (a + d)) (hi : a ≤ (i : ℕ)) : (Kad a d).degree i = a := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have hf : ({w | (Kad a d).Adj i w} : Finset (Fin (a + d)))
      = ({w | (w : ℕ) < a} : Finset (Fin (a + d))) := by
    apply Finset.filter_congr
    intro j _
    rw [Kad_adj]
    constructor
    · intro h; omega
    · intro h; omega
  rw [hf, card_lt]

theorem theta_Kad (a d : ℕ) (had : a < d) : thetaPlus (Kad a d) d = a := by
  unfold thetaPlus
  have hf : (Finset.univ.filter (fun v : Fin (a + d) => d ≤ (Kad a d).degree v))
      = ({w | (w : ℕ) < a} : Finset (Fin (a + d))) := by
    apply Finset.filter_congr
    intro i _
    by_cases hi : (i : ℕ) < a
    · rw [degree_low a d i hi]
      exact ⟨fun _ => hi, fun _ => le_refl d⟩
    · rw [degree_high a d i (by omega)]
      constructor
      · intro h; omega
      · intro h; omega
  rw [hf, card_lt]

theorem Kad_connected (a d : ℕ) (ha : 0 < a) (hd : 0 < d) : (Kad a d).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨0, by omega⟩, fun w => ?_⟩
  by_cases hw : (w : ℕ) < a
  · have h1 : (Kad a d).Adj ⟨0, by omega⟩ ⟨a, by omega⟩ := Or.inl ⟨ha, le_refl a⟩
    have h2 : (Kad a d).Adj ⟨a, by omega⟩ w := Or.inr ⟨hw, le_refl a⟩
    exact h1.reachable.trans h2.reachable
  · have h1 : (Kad a d).Adj ⟨0, by omega⟩ w := Or.inl ⟨ha, by omega⟩
    exact h1.reachable

/-- Along any walk in K_{a,d} the two sides alternate. -/
theorem walk_count (a d : ℕ) {u v : Fin (a + d)} (p : (Kad a d).Walk u v) :
    p.length + (if (u : ℕ) < a then 1 else 0)
      ≤ 2 * p.support.countP (fun x : Fin (a + d) => decide ((x : ℕ) < a)) := by
  induction p with
  | @nil x =>
    rw [Walk.length_nil, Walk.support_nil]
    by_cases hx : (x : ℕ) < a
    · rw [if_pos hx, List.countP_cons_of_pos (by simpa using hx)]
      simp
    · rw [if_neg hx]
      omega
  | @cons x y z h p ih =>
    have hxy : ((x : ℕ) < a ∧ a ≤ (y : ℕ)) ∨ ((y : ℕ) < a ∧ a ≤ (x : ℕ)) := h
    rw [Walk.length_cons, Walk.support_cons]
    by_cases hx : (x : ℕ) < a
    · rw [if_pos hx, List.countP_cons_of_pos (by simpa using hx)]
      have hy : ¬ (y : ℕ) < a := by omega
      rw [if_neg hy] at ih
      omega
    · rw [if_neg hx, List.countP_cons_of_neg (by simpa using hx)]
      have hy : (y : ℕ) < a := by omega
      rw [if_pos hy] at ih
      omega

theorem count_le (a d : ℕ) (l : List (Fin (a + d))) (hl : l.Nodup) :
    l.countP (fun x : Fin (a + d) => decide ((x : ℕ) < a)) ≤ a := by
  rw [List.countP_eq_length_filter]
  have hnd := hl.filter (fun x : Fin (a + d) => decide ((x : ℕ) < a))
  rw [← List.toFinset_card_of_nodup hnd]
  calc (List.filter (fun x : Fin (a + d) => decide ((x : ℕ) < a)) l).toFinset.card
      ≤ #{i : Fin (a + d) | (i : ℕ) < a} := by
        apply Finset.card_le_card
        intro x hx
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx.2
    _ = a := card_lt a d

/-- Every path in K_{a,d} has length at most 2a, i.e. at most 2a+1 vertices. -/
theorem Kad_path_length (a d : ℕ) {u v : Fin (a + d)} (p : (Kad a d).Walk u v) (hp : p.IsPath) :
    p.length ≤ 2 * a := by
  have h1 := walk_count a d p
  have h2 := count_le a d p.support hp.support_nodup
  split_ifs at h1 <;> omega

/-- The integer inequality behind θ₊ ≥ bound, for a = ⌊(k-1)/2⌋, m = ⌊(k-3)/4⌋, d ≥ k ≥ 9. -/
theorem arith (k d a m : ℤ) (hk : 9 ≤ k) (hd : k ≤ d) (ha1 : 2 * a ≤ k - 1) (ha2 : k - 1 ≤ 2 * a + 1)
    (hm1 : 4 * m ≤ k - 3) (hm2 : k - 3 ≤ 4 * m + 3) :
    m * d * (a + d - 1) ≤ (a - 2) * (d * d - d + m) := by
  have hcases : (k = 4 * m + 3 ∧ a = 2 * m + 1) ∨ (k = 4 * m + 4 ∧ a = 2 * m + 1) ∨
      (k = 4 * m + 5 ∧ a = 2 * m + 2) ∨ (k = 4 * m + 6 ∧ a = 2 * m + 2) := by omega
  rcases hcases with ⟨hk', ha'⟩ | ⟨hk', ha'⟩ | ⟨hk', ha'⟩ | ⟨hk', ha'⟩
  · subst ha'
    have hm : 2 ≤ m := by omega
    have e1 : 0 ≤ (m - 1) * (d - 4 * m - 3) * d :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have e2 : 0 ≤ (2 * m + 1) * (m - 2) * d := mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have e3 : 0 ≤ m * (2 * m - 1) := mul_nonneg (by omega) (by omega)
    nlinarith
  · subst ha'
    have hm : 2 ≤ m := by omega
    have e1 : 0 ≤ (m - 1) * (d - 4 * m - 3) * d :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have e2 : 0 ≤ (2 * m + 1) * (m - 2) * d := mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have e3 : 0 ≤ m * (2 * m - 1) := mul_nonneg (by omega) (by omega)
    nlinarith
  · subst ha'
    have hm : 1 ≤ m := by omega
    have e1 : 0 ≤ m * (d - 2 * m - 3) * d := mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have e2 : 0 ≤ m * m := mul_nonneg (by omega) (by omega)
    nlinarith
  · subst ha'
    have hm : 1 ≤ m := by omega
    have e1 : 0 ≤ m * (d - 2 * m - 3) * d := mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have e2 : 0 ≤ m * m := mul_nonneg (by omega) (by omega)
    nlinarith

theorem bound_le (k d : ℕ) (hk : 9 ≤ k) (hd : k ≤ d) :
    bound17 ((k - 1) / 2 + d) d k ≤ (((k - 1) / 2 : ℕ) : ℚ) := by
  obtain ⟨a, ha⟩ : ∃ a, a = (k - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (k - 3) / 4 := ⟨_, rfl⟩
  rw [← ha]
  have hint : (m : ℤ) * d * (a + d - 1) ≤ (a - 2) * (d * d - d + m) :=
    arith k d a m (by exact_mod_cast hk) (by exact_mod_cast hd) (by omega) (by omega) (by omega)
      (by omega)
  have hintQ : (m : ℚ) * d * (a + d - 1) ≤ (a - 2) * (d * d - d + m) := by exact_mod_cast hint
  exact bound_le_of k d a m (by omega) (by omega) (by omega) hintQ

/-- Conjecture 1.7 is false for every k ≥ 9: K_{⌊(k-1)/2⌋, k} with d = k is a counterexample. -/
theorem not_conjecture17At (k : ℕ) (hk : 9 ≤ k) : ¬ Conjecture17At k := by
  intro h
  obtain ⟨a, ha⟩ : ∃ a, a = (k - 1) / 2 := ⟨_, rfl⟩
  have hak : a < k := by omega
  have hb : bound17 (a + k) k k ≤ (a : ℚ) := by
    have := bound_le k k hk le_rfl
    rw [← ha] at this
    exact this
  obtain ⟨u, v, p, hp, hlen⟩ :=
    h (a + k) k (by omega) (by omega) (by omega) le_rfl (by omega) (Kad a k)
      (Kad_connected a k (by omega) (by omega))
      (by rw [theta_Kad a k hak]; exact hb)
  have := Kad_path_length a k p hp
  omega

/-- The same family with any d ≥ k (n = ⌊(k-1)/2⌋ + d). -/
theorem counterexample_all_d (k d : ℕ) (hk : 9 ≤ k) (hd : k ≤ d) :
    (Kad ((k - 1) / 2) d).Connected ∧
    bound17 ((k - 1) / 2 + d) d k ≤ (thetaPlus (Kad ((k - 1) / 2) d) d : ℚ) ∧
    ∀ (u v : Fin ((k - 1) / 2 + d)) (p : (Kad ((k - 1) / 2) d).Walk u v),
      p.IsPath → p.length ≠ k := by
  refine ⟨Kad_connected _ _ (by omega) (by omega), ?_, ?_⟩
  · rw [theta_Kad _ _ (by omega)]; exact bound_le k d hk hd
  · intro u v p hp
    have := Kad_path_length _ _ p hp
    omega

/-! ### k = 5, 6: K_{2,k} with d = k -/

theorem bound_m0 (n d k : ℕ) (h1 : 3 ≤ k) (h2 : k < 7) : bound17 n d k = 2 := by
  unfold bound17
  simp only [floor_m k 0 (by omega) (by omega)]
  simp

theorem not_conjecture17At_5_6 (k : ℕ) (h5 : 5 ≤ k) (h6 : k ≤ 6) : ¬ Conjecture17At k := by
  intro h
  obtain ⟨u, v, p, hp, hlen⟩ :=
    h (2 + k) k (by omega) (by omega) (by omega) le_rfl (by omega) (Kad 2 k)
      (Kad_connected 2 k (by omega) (by omega))
      (by rw [theta_Kad 2 k (by omega), bound_m0 _ _ _ (by omega) (by omega)]; norm_num)
  have := Kad_path_length 2 k p hp
  omega

/-! ### k = 4: the double star with centres 0 and 4 on `Fin 8` -/

/-- Centre 0 is joined to 1, 2, 3, 4; centre 4 is joined to 0, 5, 6, 7. -/
def DS : SimpleGraph (Fin 8) where
  Adj i j := ((i : ℕ) = 0 ∧ 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 4) ∨ ((j : ℕ) = 0 ∧ 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 4)
    ∨ ((i : ℕ) = 4 ∧ 5 ≤ (j : ℕ)) ∨ ((j : ℕ) = 4 ∧ 5 ≤ (i : ℕ))
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun _ h => by rcases h with h | h | h | h <;> omega⟩

instance : DecidableRel DS.Adj := fun i j =>
  inferInstanceAs (Decidable (((i : ℕ) = 0 ∧ 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 4)
    ∨ ((j : ℕ) = 0 ∧ 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 4)
    ∨ ((i : ℕ) = 4 ∧ 5 ≤ (j : ℕ)) ∨ ((j : ℕ) = 4 ∧ 5 ≤ (i : ℕ))))

theorem DS_theta : thetaPlus DS 4 = 2 := by
  unfold thetaPlus
  simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  decide +kernel

theorem DS_connected : DS.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨0, by norm_num⟩, fun w => ?_⟩
  by_cases h0 : (w : ℕ) = 0
  · have hw : w = ⟨0, by norm_num⟩ := Fin.ext h0
    subst hw
    exact SimpleGraph.Reachable.refl _
  · by_cases h4 : (w : ℕ) ≤ 4
    · have h1 : DS.Adj ⟨0, by norm_num⟩ w := Or.inl ⟨rfl, by omega, h4⟩
      exact h1.reachable
    · have h1 : DS.Adj ⟨0, by norm_num⟩ ⟨4, by norm_num⟩ := Or.inl ⟨rfl, by norm_num, by norm_num⟩
      have h2 : DS.Adj ⟨4, by norm_num⟩ w := Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
      exact h1.reachable.trans h2.reachable

theorem DS_five : ∀ a b : Fin 8, DS.Adj a b → ∀ c : Fin 8, DS.Adj b c → ∀ d : Fin 8, DS.Adj c d →
    ∀ e : Fin 8, DS.Adj d e → ¬ [a, b, c, d, e].Nodup := by
  decide +kernel

theorem DS_no_path {u v : Fin 8} (p : DS.Walk u v) (hp : p.IsPath) : p.length ≠ 4 := by
  intro hlen
  have hc := p.isChain_adj_support
  have hn := hp.support_nodup
  have hl : p.support.length = 5 := by rw [Walk.length_support, hlen]
  generalize p.support = l at hc hn hl
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, l⟩⟩⟩⟩⟩⟩
  all_goals simp only [List.length_cons, List.length_nil] at hl
  all_goals try omega
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
  exact DS_five a b hc.1 c hc.2.1 d hc.2.2.1 e hc.2.2.2 hn

theorem not_conjecture17At_4 : ¬ Conjecture17At 4 := by
  intro h
  obtain ⟨u, v, p, hp, hlen⟩ :=
    h 8 4 (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) DS DS_connected
      (by rw [DS_theta, bound_m0 _ _ _ (by norm_num) (by norm_num)]; norm_num)
  exact DS_no_path p hp hlen

/-! ### Summary -/

/-- Conjecture 1.7 fails for k = 4, 5, 6 and for every k ≥ 9. -/
theorem not_conjecture17At_of (k : ℕ) (hk : 4 ≤ k) (h7 : k ≠ 7) (h8 : k ≠ 8) :
    ¬ Conjecture17At k := by
  rcases (show k = 4 ∨ (5 ≤ k ∧ k ≤ 6) ∨ 9 ≤ k by omega) with rfl | hk' | hk'
  · exact not_conjecture17At_4
  · exact not_conjecture17At_5_6 k hk'.1 hk'.2
  · exact not_conjecture17At k hk'

theorem not_conjecture17 : ¬ Conjecture17 := fun h => not_conjecture17At 9 le_rfl (h 9)

end GanTanHuang17

#print axioms GanTanHuang17.not_conjecture17At
#print axioms GanTanHuang17.counterexample_all_d
#print axioms GanTanHuang17.not_conjecture17At_of
#print axioms GanTanHuang17.not_conjecture17
