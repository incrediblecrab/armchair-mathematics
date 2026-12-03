REPORT:

**Neither `answer_P` nor `answer_notP` was proved.** The singleton-block step succeeded with a stronger bound: under the inverse-cut hypotheses from the research log, **\(B\mathbf1\ge 2\mathbf1\) over \(\mathbb Q\)**, before rounding. Consequently every integer count vector \(x\ge0\) with \(Mx\ge\mathbf1\) has at least two clones in every block. The inverse-cut hypotheses are inputs to this result; these runs did not re-prove the inverse reduction.

Here is the row argument. Fix \(j\), write \(w_t=B_{jt}\), and let \(W=\sum_t w_t\). Since \(BM=I\), \(\sum_t w_tM_{tj}=1\), so \(j\) has a predecessor. It also has a successor \(k\) whenever \(Mx\ge\mathbf1\) for some \(x\ge0\), since a sink has a nonpositive row.

- If some \(i\to j\) has no alternative two-step route to \(j\), the whole-unit cut gives \(w_i\ge1\). Since \(i\to j\to k\), asymmetry gives \(k\ne i\), and \(M_{ik}\) is either \(1\) or \(-1\). Set \(s=M_{ik}\). Because \(k\ne j\), the off-diagonal inverse identity gives \(W=\sum_t w_t(1+sM_{tk})\). Every term is nonnegative, and term \(i\) is \(2w_i\). Thus \(W\ge2\).
- Otherwise every predecessor has a successor among the predecessors. Starting at one predecessor and following two such arcs gives three **distinct** predecessors \(a,b,c\): a repetition would be a loop or a two-cycle. Each has weight at least \(1/2\) by the half-unit cuts. The diagonal inverse identity gives \(W+1=\sum_t w_t(1+M_{tj})\ge2(w_a+w_b+w_c)\ge3\). Again \(W\ge2\).

Now \(x=B(Mx)\ge B\mathbf1\) because \(B\ge0\). For minimum-total-mass positive integer counts \(x\), write \(g=Mx\ge\mathbf1\). Deleting one clone from every block in any nonempty \(T\) keeps every block positive. It strictly lowers mass, so some row must block the deletion: **\((M\mathbf1_T)_i\ge g_i\)**.

**What remains is the signing, not positivity.** For any parity-compatible \(s\in\{-1,0,1\}^V\), both rounded halves are positive and smaller. Their gaps are \((g+Ms)/2\) and \((g-Ms)/2\). Thus minimality forces both \((Ms)_i\le-g_i\) for some \(i\) and \((Ms)_k\ge g_k\) for some \(k\). A contradiction would follow from a signing with \(Ms\ge2\mathbf1-g\).

The last run proved an exact criterion for such a signing. Put \(A_i=\{j:x_j\text{ is odd},\,M_{ij}\ne0\}\). Row \(i\) can reserve \(R_i\subseteq A_i\); rows sharing a reserved column must agree on its sign. A signing exists **iff** compatible reservations exist with \(g_i-|A_i|+2|R_i|\ge2\) for every \(i\). A signing gives the criterion by reserving exactly the columns contributing \(+1\); conversely, honoring the reservations works even if every unreserved active column contributes \(-1\). Distinct tickets suffice but are not necessary. I did not establish the required reservations from the graph cuts. In particular, if some \(x_j=2\), *both* rounded halves have coordinate \(1\) there, so the proved floor itself rules out either half being feasible. The floor settles the proposed structural step, but is not by itself a route to halving.

The following are the successful Lean blocks from turns 3, 5, and 7, respectively. Each exited 0 with no `sorry`; the warnings were in the supplied library.

```lean
namespace CloneFloor

open _root_.Problem.Problem (signedNeighbor)

noncomputable abbrev coeff {V : Type} [Fintype V] (r : V → V → Prop) (a b : V) : ℚ :=
  (signedNeighbor r a b : ℚ)

private theorem coeff_bounds {V : Type} [Fintype V] (r : V → V → Prop) (a b : V) :
    -1 ≤ coeff r a b ∧ coeff r a b ≤ 1 := by
  classical
  unfold coeff signedNeighbor
  split_ifs <;> norm_num

private theorem coeff_arc {V : Type} [Fintype V] {r : V → V → Prop} {a b : V}
    (h : r a b) : coeff r a b = 1 := by
  classical
  simp [coeff, signedNeighbor, firstNeighbors, secondNeighbors, h]

private theorem coeff_nonarc {V : Type} [Fintype V] {r : V → V → Prop} {a b : V}
    (h : ¬ r a b) : coeff r a b ≤ 0 := by
  classical
  have hn : b ∉ firstNeighbors r a := by simpa [firstNeighbors] using h
  simp only [coeff, signedNeighbor, if_neg hn]
  split_ifs <;> norm_num

private theorem three_le_sum {V : Type} [Fintype V] (f : V → ℚ) (hf : ∀ t, 0 ≤ f t)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f a + f b + f c ≤ ∑ t, f t := by
  classical
  calc
    _ = ∑ t ∈ ({a, b, c} : Finset V), f t := by simp [hab, hac, hbc, add_assoc]
    _ ≤ ∑ t, f t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun t _ _ => hf t)

theorem inverse_row_floor {V : Type} [Fintype V] {r : V → V → Prop} (hr : IsOriented r)
    (j : V) (w : V → ℚ) (hw : ∀ t, 0 ≤ w t)
    (diag : (∑ t, w t * coeff r t j) = 1)
    (off : ∀ k, j ≠ k → (∑ t, w t * coeff r t k) = 0)
    (succ : ∃ k, r j k)
    (half : ∀ i, r i j → 1 ≤ 2 * w i)
    (whole : ∀ i, r i j → (¬ ∃ k, r i k ∧ r k j) → 1 ≤ w i) :
    2 ≤ ∑ t, w t := by
  classical
  have total (k : V) (s : ℚ) :
      (∑ t, w t * (1 + s * coeff r t k)) =
        (∑ t, w t) + s * (∑ t, w t * coeff r t k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have single (i : V) (hi : r i j) : 2 * w i ≤ ∑ t, w t := by
    obtain ⟨k, hk⟩ := succ
    have hjk : j ≠ k := by
      intro e
      exact hr.loopless j (by simpa only [← e] using hk)
    have hki : k ≠ i := by
      intro e
      exact hr.asymmetric hi (by simpa only [e] using hk)
    obtain ⟨s, hs, hv⟩ : ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ s * coeff r i k = 1 := by
      by_cases h : r i k
      · exact ⟨1, Or.inl rfl, by simp [coeff_arc h]⟩
      · have path : ∃ u, r i u ∧ r u k := ⟨j, hi, hk⟩
        exact ⟨-1, Or.inr rfl, by
          simp [coeff, signedNeighbor, firstNeighbors, secondNeighbors, hki, h, path]⟩
    have hn (t : V) : 0 ≤ w t * (1 + s * coeff r t k) := by
      apply mul_nonneg (hw t)
      obtain ⟨hl, hu⟩ := coeff_bounds r t k
      rcases hs with h | h <;> rw [h] <;> linarith
    have hle := Finset.single_le_sum (f := fun t => w t * (1 + s * coeff r t k))
      (s := Finset.univ) (fun t _ => hn t) (Finset.mem_univ i)
    rw [total, off k hjk, hv] at hle
    linarith
  by_cases clean : ∃ i, r i j ∧ ¬ ∃ k, r i k ∧ r k j
  · obtain ⟨i, hi, hc⟩ := clean
    linarith [single i hi, whole i hi hc]
  · have alt (i : V) (hi : r i j) : ∃ k, r i k ∧ r k j := by
      by_contra hn
      exact clean ⟨i, hi, hn⟩
    have pred : ∃ i, r i j := by
      by_contra! h
      have hn := Finset.sum_nonpos (s := (Finset.univ : Finset V))
        (fun t _ => mul_nonpos_of_nonneg_of_nonpos (hw t) (coeff_nonarc (h t)))
      linarith
    obtain ⟨a, ha⟩ := pred
    obtain ⟨b, ab, hb⟩ := alt a ha
    obtain ⟨c, bc, hc⟩ := alt b hb
    have hab : a ≠ b := by
      intro e
      exact hr.loopless b (by simpa only [e] using ab)
    have hbc : b ≠ c := by
      intro e
      exact hr.loopless c (by simpa only [e] using bc)
    have hac : a ≠ c := by
      intro e
      exact hr.asymmetric ab (by simpa only [← e] using bc)
    have le := three_le_sum (fun t => w t * (1 + 1 * coeff r t j))
      (fun t => mul_nonneg (hw t) (by linarith [(coeff_bounds r t j).1]))
      hab hac hbc
    rw [total, diag] at le
    simp only [coeff_arc ha, coeff_arc hb, coeff_arc hc] at le
    linarith [half a ha, half b hb, half c hc]

theorem counts_floor {V : Type} [Fintype V] [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) (B : V → V → ℚ) (hB : ∀ j i, 0 ≤ B j i)
    (inv : ∀ j k, (∑ t, B j t * coeff r t k) = if j = k then 1 else 0)
    (half : ∀ i j, r i j → 1 ≤ 2 * B j i)
    (whole : ∀ i j, r i j → (¬ ∃ k, r i k ∧ r k j) → 1 ≤ B j i)
    (x : V → ℕ) (gap : ∀ i, 1 ≤ ∑ t, coeff r i t * (x t : ℚ)) (j : V) :
    2 ≤ x j := by
  classical
  have succ : ∃ k, r j k := by
    by_contra! hn
    have hle := Finset.sum_nonpos (s := (Finset.univ : Finset V))
      (fun t _ => mul_nonpos_of_nonpos_of_nonneg (coeff_nonarc (hn t))
        (Nat.cast_nonneg (x t) : (0 : ℚ) ≤ x t))
    linarith [gap j]
  have floor := inverse_row_floor hr j (B j) (hB j)
    (by simpa using inv j j) (fun k hk => by simpa [hk] using inv j k)
    succ (fun i => half i j) (fun i => whole i j)
  have bound : (2 : ℚ) ≤ x j := calc
    2 ≤ ∑ i, B j i := floor
    _ ≤ ∑ i, B j i * ∑ t, coeff r i t * (x t : ℚ) :=
      Finset.sum_le_sum fun i _ => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (gap i) (hB j i)
    _ = (x j : ℚ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.sum_mul, inv]
      simp [ite_mul]
  exact_mod_cast bound

end CloneFloor
```

```lean
namespace CloneRounding

def row {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ) (i : V) : ℤ :=
  ∑ t, M i t * x t

def LeastMass {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ) : Prop :=
  ∀ y : V → ℤ, (∀ j, 0 < y j) → (∀ i, 0 < row M y i) → (∑ j, x j) ≤ ∑ j, y j

theorem blocking_decrement {V : Type} [Fintype V] {M : V → V → ℤ} {x : V → ℤ}
    (least : LeastMass M x) (d : V → ℤ) (safe : ∀ j, d j < x j)
    (mass : 0 < ∑ j, d j) :
    ∃ i, row M x i ≤ row M d i := by
  classical
  by_contra! h
  have eqn (i : V) : row M (fun j => x j - d j) i = row M x i - row M d i := by
    simp [row, mul_sub, Finset.sum_sub_distrib]
  have le := least (fun j => x j - d j) (fun j => sub_pos.mpr (safe j))
    (fun i => (eqn i).symm ▸ sub_pos.mpr (h i))
  rw [Finset.sum_sub_distrib] at le
  omega

theorem subset_blocker {V : Type} [Fintype V] {M : V → V → ℤ} {x : V → ℤ}
    (least : LeastMass M x) (floor : ∀ j, 2 ≤ x j) (T : Finset V) (hne : T.Nonempty) :
    ∃ i, row M x i ≤ ∑ t ∈ T, M i t := by
  classical
  let d : V → ℤ := fun t => if t ∈ T then 1 else 0
  have safe (j : V) : d j < x j := by
    have := floor j
    dsimp [d]
    split <;> omega
  obtain ⟨a, ha⟩ := hne
  have mass : 0 < ∑ t, d t := Finset.sum_pos'
    (fun t _ => by dsimp [d]; split <;> decide)
    ⟨a, Finset.mem_univ _, by simp [d, ha]⟩
  obtain ⟨i, hi⟩ := blocking_decrement least d safe mass
  refine ⟨i, hi.trans_eq ?_⟩
  calc
    row M d i = ∑ t ∈ Finset.univ.filter (fun t => t ∈ T), M i t := by
      simp only [row, d, Finset.sum_filter, mul_ite, mul_one, mul_zero]
    _ = _ := by simp

theorem halving_identity {V : Type} [Fintype V] (M : V → V → ℤ) (x s : V → ℤ)
    (parity : ∀ j, (x j + s j) % 2 = 0) (a : V) :
    2 * row M (fun j => (x j + s j) / 2) a = row M x a + row M s a := by
  classical
  simp only [row, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have ht : 2 * ((x t + s t) / 2) = x t + s t := by
    have := parity t
    omega
  calc
    2 * (M a t * ((x t + s t) / 2)) = M a t * (2 * ((x t + s t) / 2)) := by ring
    _ = M a t * x t + M a t * s t := by rw [ht, mul_add]

theorem halving_gap_iff {V : Type} [Fintype V] (M : V → V → ℤ) (x s : V → ℤ)
    (parity : ∀ j, (x j + s j) % 2 = 0) :
    (∀ i, 0 < row M (fun j => (x j + s j) / 2) i) ↔
      ∀ i, 2 - row M x i ≤ row M s i := by
  constructor <;> intro h i <;> have := h i <;> have := halving_identity M x s parity i <;> omega

theorem signing_obstruction {V : Type} [Fintype V] [Nonempty V]
    {M : V → V → ℤ} {x : V → ℤ} (least : LeastMass M x)
    (floor : ∀ j, 2 ≤ x j) (s : V → ℤ)
    (box : ∀ j, -1 ≤ s j ∧ s j ≤ 1) (parity : ∀ j, (x j + s j) % 2 = 0) :
    (∃ i, row M s i ≤ -row M x i) ∧ (∃ k, row M x k ≤ row M s k) := by
  classical
  let y (j : V) := (x j + s j) / 2
  let z (j : V) := x j - y j
  have bounds (j : V) : 0 < y j ∧ y j < x j := by
    have hx := floor j
    have hp := parity j
    obtain ⟨hl, hu⟩ := box j
    dsimp [y]
    omega
  have mass (f : V → ℤ) (hf : ∀ j, 0 < f j) : 0 < ∑ j, f j :=
    Finset.sum_pos' (fun j _ => (hf j).le)
      ⟨Classical.choice ‹Nonempty V›, Finset.mem_univ _, hf _⟩
  obtain ⟨k, hk⟩ := blocking_decrement least y (fun j => (bounds j).2)
    (mass y (fun j => (bounds j).1))
  obtain ⟨i, hi⟩ := blocking_decrement least z
    (fun j => sub_lt_self _ (bounds j).1)
    (mass z (fun j => sub_pos.mpr (bounds j).2))
  have hz : row M z i = row M x i - row M y i := by
    simp [row, z, mul_sub, Finset.sum_sub_distrib]
  have bi : 2 * row M y i = row M x i + row M s i := halving_identity M x s parity i
  have bk : 2 * row M y k = row M x k + row M s k := halving_identity M x s parity k
  exact ⟨⟨i, by omega⟩, ⟨k, by omega⟩⟩

end CloneRounding
```

```lean
namespace CloneReservation

def gap {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ) (i : V) : ℤ :=
  ∑ j, M i j * x j

noncomputable def active {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ)
    (i : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun j => x j % 2 = 1 ∧ M i j ≠ 0)

private theorem mask_sum {V : Type} [Fintype V] (S : Finset V) [DecidablePred (· ∈ S)] :
    (∑ j : V, if j ∈ S then (1 : ℤ) else 0) = S.card := by
  rw [← Finset.sum_filter]
  simp

theorem compatible_signing {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ)
    (unit : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1)
    (R : V → Finset V) (sub : ∀ i, R i ⊆ active M x i)
    (compat : ∀ i k j, j ∈ R i → j ∈ R k → M i j = M k j)
    (demand : ∀ i, 2 ≤ gap M x i - ((active M x i).card : ℤ) + 2 * (R i).card) :
    ∃ s : V → ℤ, (∀ j, -1 ≤ s j ∧ s j ≤ 1) ∧ (∀ j, (x j + s j) % 2 = 0) ∧
      ∀ i, 2 - gap M x i ≤ gap M s i := by
  classical
  let pos (j : V) := ∃ k, j ∈ R k ∧ M k j = 1
  let s (j : V) : ℤ := if x j % 2 = 1 then (if pos j then 1 else -1) else 0
  refine ⟨s, fun j => ?_, fun j => ?_, fun i => ?_⟩
  · dsimp [s]
    split_ifs <;> decide
  · dsimp [s]
    split_ifs <;> omega
  · have one (j : V) (hj : j ∈ R i) : M i j * s j = 1 := by
      obtain ⟨ho, hn⟩ : x j % 2 = 1 ∧ M i j ≠ 0 := by
        simpa [active] using sub i hj
      rcases unit i j with h | h | h
      · have no : ¬ pos j := by
          rintro ⟨k, hk, hp⟩
          have := compat i k j hj hk
          omega
        simp [s, ho, no, h]
      · exact (hn h).elim
      · have yes : pos j := ⟨i, hj, h⟩
        simp [s, ho, yes, h]
    have point (j : V) :
        2 * (if j ∈ R i then (1 : ℤ) else 0) -
          (if j ∈ active M x i then 1 else 0) ≤ M i j * s j := by
      by_cases hj : j ∈ R i
      · simp [hj, sub i hj, one j hj]
      · by_cases ho : x j % 2 = 1
        · rcases unit i j with h | h | h <;> by_cases hp : pos j <;>
            simp [hj, active, ho, h, s, hp]
        · simp [hj, active, ho, s]
    have all := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun j _ => point j)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mask_sum, mask_sum] at all
    change 2 - gap M x i ≤ ∑ j, M i j * s j
    linarith [demand i]

theorem signing_iff_reservations {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ)
    (unit : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) :
    (∃ s : V → ℤ, (∀ j, -1 ≤ s j ∧ s j ≤ 1) ∧ (∀ j, (x j + s j) % 2 = 0) ∧
      ∀ i, 2 - gap M x i ≤ gap M s i) ↔
    ∃ R : V → Finset V, (∀ i, R i ⊆ active M x i) ∧
      (∀ i k j, j ∈ R i → j ∈ R k → M i j = M k j) ∧
      ∀ i, 2 ≤ gap M x i - ((active M x i).card : ℤ) + 2 * (R i).card := by
  classical
  constructor
  · rintro ⟨s, box, parity, good⟩
    let R (i : V) := (active M x i).filter (fun j => M i j * s j = 1)
    refine ⟨R, fun i => Finset.filter_subset _ _, ?_, ?_⟩
    · intro i k j hi hk
      have ei : M i j * s j = 1 := (Finset.mem_filter.mp hi).2
      have ek : M k j * s j = 1 := (Finset.mem_filter.mp hk).2
      have hn : s j ≠ 0 := by
        intro h
        simp [h] at ei
      exact mul_right_cancel₀ hn (ei.trans ek.symm)
    · intro i
      have point (j : V) :
          2 * (if j ∈ R i then (1 : ℤ) else 0) -
            (if j ∈ active M x i then 1 else 0) = M i j * s j := by
        obtain ⟨hl, hu⟩ := box j
        have hp := parity j
        by_cases ho : x j % 2 = 1
        · have hs : s j = -1 ∨ s j = 1 := by omega
          rcases hs with hs | hs <;> rcases unit i j with hm | hm | hm <;>
            norm_num [R, active, ho, hs, hm]
        · have hs : s j = 0 := by omega
          simp [R, active, ho, hs]
      have eqn := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => point j)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mask_sum, mask_sum] at eqn
      have hi := good i
      change 2 - gap M x i ≤ ∑ j, M i j * s j at hi
      linarith
  · rintro ⟨R, sub, compat, demand⟩
    exact compatible_signing M x unit R sub compat demand

theorem distinct_tickets_suffice {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ)
    (unit : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1)
    (q : V → ℕ) (pick : ∀ i, Fin (q i) ↪ V)
    (mem : ∀ i a, pick i a ∈ active M x i)
    (apart : ∀ i k a b, pick i a = pick k b → i = k)
    (demand : ∀ i, 2 ≤ gap M x i - ((active M x i).card : ℤ) + 2 * q i) :
    ∃ s : V → ℤ, (∀ j, -1 ≤ s j ∧ s j ≤ 1) ∧ (∀ j, (x j + s j) % 2 = 0) ∧
      ∀ i, 2 - gap M x i ≤ gap M s i := by
  classical
  apply compatible_signing M x unit (fun i => Finset.univ.map (pick i))
  · intro i j hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hj
    exact mem i a
  · intro i k j hi hk
    obtain ⟨a, _, ea⟩ := Finset.mem_map.mp hi
    obtain ⟨b, _, eb⟩ := Finset.mem_map.mp hk
    exact congrArg (fun t => M t j) (apart i k a b (ea.trans eb.symm))
  · intro i
    simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using demand i

end CloneReservation
```
