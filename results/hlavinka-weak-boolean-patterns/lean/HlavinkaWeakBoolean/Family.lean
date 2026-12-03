import HlavinkaWeakBoolean.Main

/-!
# Conjecture 5.5 of Hlavinka (arXiv:2611.12751v1) fails for every k ≥ 3

For `k ≥ 2` put `n = 4k − 1`. Let `L` and `R` be the bipartite Coxeter words on `s₁, …, s_{2k−1}` and
on `s_{2k}, …, s_{4k−2}`, and let `B⁻` be `B` without its last letter. The word
`R^{k−1} R⁻ s_{2k−1} s_{2k} L^{k−1} L⁻` uses each of `s₁, …, s_{4k−2}` exactly `k` times, and its
product is

  `w_k = (4k−1, 4k−2, 2k−2, 2k−3, …, 3, 1, 2, 2k−1, 4k−3, 4k−4, …, 2k)`

(`wk_apply`). The entry `2k − 1` lies in exactly two inversions. Deleting it gives
`w′_k = (4k−2, 4k−3, 2k−2, …, 3, 1, 2, 4k−4, …, 2k−1)`, a pattern of `w_k` (`contains_wk_wp`) with
at least `4k² − 2k − 2` inversions (`inv_wp`). So `inv w_k ≥ 4k² − 2k` (`inv_wk`), which is at least the
length of the word; by `inv_wordProd_le` the word is reduced and `w_k` is weak `k`-boolean
(`weakBoolean_wk`). A word over `s₁, …, s_{4k−3}` using each letter at most `k` times has at most
`k (4k − 3)` letters, fewer than `4k² − 2k − 2` when `k ≥ 3`, so `w′_k` is not weak `k`-boolean
(`not_weakBoolean_wp`).

The product of the word is computed on ℕ (`natProd`). `L` acts on positions `0, …, 2k − 1` as a
rotation of the cycle `0 → 2 → ⋯ → 2k − 2 → 2k − 1 → 2k − 3 → ⋯ → 1 → 0`, so `L^k` reverses the
block (`rot_self`); `R` does the same on positions `2k − 1, …, 4k − 2`. Positions and letters are
0-indexed as in `Main.lean`: letter `i` stands for `s_{i+1}`.
-/

namespace Hlavinka55

open Equiv Finset

/-! ### Words as functions on ℕ -/

/-- `nsw i` swaps `i` and `i + 1` in ℕ. -/
def nsw (i x : ℕ) : ℕ := if x = i then i + 1 else if x = i + 1 then i else x

/-- The product `s_{a₁} ∘ ⋯ ∘ s_{aₗ}` of a word, as a function on ℕ. -/
def natProd : List ℕ → ℕ → ℕ
  | [] => id
  | i :: a => fun x => nsw i (natProd a x)

theorem nsw_nsw (i x : ℕ) : nsw i (nsw i x) = x := by
  have hs : i + 1 ≠ i := by omega
  by_cases hx : x = i
  · simp [nsw, hx, hs]
  · by_cases hy : x = i + 1
    · simp [nsw, hy, hs]
    · simp [nsw, hx, hy]

theorem natProd_nil (x : ℕ) : natProd [] x = x := rfl

theorem natProd_cons (i : ℕ) (a : List ℕ) (x : ℕ) : natProd (i :: a) x = nsw i (natProd a x) := rfl

theorem natProd_append (a b : List ℕ) (x : ℕ) : natProd (a ++ b) x = natProd a (natProd b x) := by
  induction a with
  | nil => rfl
  | cons i a ih => exact congrArg (nsw i) ih

theorem natProd_flatten_replicate (j : ℕ) (l : List ℕ) (x : ℕ) :
    natProd (List.replicate j l).flatten x = (natProd l)^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [List.replicate_succ, List.flatten_cons, natProd_append, ih,
      Function.iterate_succ_apply']

/-- On values, `sw n i` is `nsw i`. -/
theorem sw_val (n i : ℕ) (hi : i + 1 < n) (y : Fin n) : (sw n i y : ℕ) = nsw i y := by
  rw [sw, dif_pos hi]
  unfold nsw
  by_cases h1 : (y : ℕ) = i
  · have hy : y = ⟨i, by omega⟩ := Fin.ext h1
    rw [hy]
    simp
  · by_cases h2 : (y : ℕ) = i + 1
    · have hy : y = ⟨i + 1, hi⟩ := Fin.ext h2
      rw [hy]
      simp
    · have n1 : y ≠ ⟨i, by omega⟩ := fun h => h1 (by simp [h])
      have n2 : y ≠ ⟨i + 1, hi⟩ := fun h => h2 (by simp [h])
      rw [swap_apply_of_ne_of_ne n1 n2, if_neg h1, if_neg h2]

/-- On `Fin n`, `wordProd` is `natProd` on values. -/
theorem wordProd_val (n : ℕ) (a : List ℕ) (ha : IsWord n a) (x : Fin n) :
    (wordProd n a x : ℕ) = natProd a x := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    have hi : i + 1 < n := ha i (by simp)
    have ht : IsWord n a := fun j hj => ha j (by simp [hj])
    have hc : wordProd n (i :: a) = sw n i * wordProd n a := by simp [wordProd]
    rw [hc, Perm.mul_apply, natProd_cons, ← ih ht]
    exact sw_val n i hi _

/-- A product of letters that pairwise differ by at least 2 (so the swaps are disjoint). -/
theorem natProd_sparse (l : List ℕ) (hl : l.Pairwise (fun a b => a + 2 ≤ b ∨ b + 2 ≤ a)) (x : ℕ) :
    natProd l x = if x ∈ l then x + 1 else if 0 < x ∧ x - 1 ∈ l then x - 1 else x := by
  induction l with
  | nil => simp [natProd_nil]
  | cons i l ih =>
    obtain ⟨hsep, ht⟩ := List.pairwise_cons.mp hl
    rw [natProd_cons, ih ht]
    by_cases hx : x ∈ l
    · have h := hsep x hx
      simp [List.mem_cons, hx, nsw] <;> (try split_ifs) <;> omega
    · by_cases hy : x - 1 ∈ l
      · have h := hsep (x - 1) hy
        by_cases hpos : 0 < x <;>
          simp [List.mem_cons, hx, hy, hpos, nsw] <;> (try split_ifs) <;> omega
      · simp [List.mem_cons, hx, hy, nsw] <;> (try split_ifs) <;> omega

/-- Letters below `N` with a fixed parity are pairwise at distance at least 2. -/
theorem pairwise_filter_range (N : ℕ) (p : ℕ → Bool) (hp : ∀ a b, p a → p b → a % 2 = b % 2) :
    ((List.range N).filter p).Pairwise (fun a b => a + 2 ≤ b ∨ b + 2 ≤ a) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append]
    cases hN : p N with
    | false => simpa [List.filter_cons, hN] using ih
    | true =>
      have hlast : List.filter p [N] = [N] := by simp [List.filter_cons, hN]
      rw [hlast, List.pairwise_append]
      refine ⟨ih, by simp, ?_⟩
      intro a ha b hb
      have hb' : b = N := by simpa using hb
      subst b
      obtain ⟨hr, hpa⟩ := List.mem_filter.mp ha
      have hlt : a < N := List.mem_range.mp hr
      have hpar := hp a N hpa hN
      left
      omega

theorem count_filter_range (N : ℕ) (p : ℕ → Bool) (i : ℕ) :
    ((List.range N).filter p).count i = if i < N ∧ p i then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.count_append, ih]
    by_cases hi : i = N
    · subst i
      cases hN : p N <;> simp [List.filter_cons, hN, List.count_cons]
    · have hm : i ∉ List.filter p [N] := by
        intro h
        exact hi (by simpa using (List.mem_filter.mp h).1)
      have hlt : i < N.succ ↔ i < N := by omega
      simp only [List.count_eq_zero_of_not_mem hm, Nat.add_zero, hlt]

/-! ### The bipartite Coxeter words (letter `i` stands for `s_{i+1}`) -/

/-- `L⁻ = s₂ s₄ ⋯ s_{2k−2} s₁ s₃ ⋯ s_{2k−3}`: the word `L` without its last letter. -/
def Lm (k : ℕ) : List ℕ :=
  (List.range (2 * k - 2)).filter (fun i => i % 2 = 1) ++
    (List.range (2 * k - 2)).filter (fun i => i % 2 = 0)

/-- `L = s₂ s₄ ⋯ s_{2k−2} s₁ s₃ ⋯ s_{2k−1}`, the bipartite Coxeter word on `s₁, …, s_{2k−1}`. -/
def Lw (k : ℕ) : List ℕ := Lm k ++ [2 * k - 2]

/-- `R⁻ = s_{2k+1} s_{2k+3} ⋯ s_{4k−3} s_{2k+2} s_{2k+4} ⋯ s_{4k−2}`: the word `R` without its last
letter. -/
def Rm (k : ℕ) : List ℕ :=
  (List.range (4 * k - 3)).filter (fun i => 2 * k ≤ i ∧ i % 2 = 0) ++
    (List.range (4 * k - 2)).filter (fun i => 2 * k + 1 ≤ i ∧ i % 2 = 1)

/-- `R = s_{2k+1} ⋯ s_{4k−3} s_{2k+2} ⋯ s_{4k−2} s_{2k}`, the bipartite Coxeter word on
`s_{2k}, …, s_{4k−2}`. -/
def Rw (k : ℕ) : List ℕ := Rm k ++ [2 * k - 1]

/-- The word `R^{k−1} R⁻ s_{2k−1} s_{2k} L^{k−1} L⁻` in `S_{4k−1}`. -/
def kword (k : ℕ) : List ℕ :=
  (List.replicate (k - 1) (Rw k)).flatten ++ Rm k ++ [2 * k - 2, 2 * k - 1] ++
    (List.replicate (k - 1) (Lw k)).flatten ++ Lm k

/-- For `k = 3` this is `R² R⁻ (5, 6) L² L⁻` with `R = (7, 9, 8, 10, 6)` and `L = (2, 4, 1, 3, 5)`,
written with letters `s_j ↦ j - 1`. -/
theorem kword_three : kword 3 =
    [6, 8, 7, 9, 5, 6, 8, 7, 9, 5, 6, 8, 7, 9, 4, 5, 1, 3, 0, 2, 4, 1, 3, 0, 2, 4, 1, 3, 0, 2] := by
  decide

theorem natProd_Lm (k : ℕ) (x : ℕ) : natProd (Lm k) x = natProd (Lw k) (nsw (2 * k - 2) x) := by
  simp only [Lw, natProd_append, natProd_cons, natProd_nil, nsw_nsw]

theorem natProd_Rm (k : ℕ) (x : ℕ) : natProd (Rm k) x = natProd (Rw k) (nsw (2 * k - 1) x) := by
  simp only [Rw, natProd_append, natProd_cons, natProd_nil, nsw_nsw]

/-! ### Powers of a bipartite Coxeter element: a rotation -/

/-- Where the local position `y < 2k` of a block of size `2k` goes after `j ≤ k` applications of
`L`: even positions move up by 2 until the top, then odd positions move down by 2. -/
def blk (k j y : ℕ) : ℕ :=
  if y % 2 = 0 then (if y / 2 + j < k then y + 2 * j else 4 * k - 1 - y - 2 * j)
  else (if j ≤ y / 2 then y - 2 * j else 2 * j - y - 1)

/-- `blk` on the block `b, …, b + 2k − 1`, the identity elsewhere. -/
def rot (b k j x : ℕ) : ℕ := if b ≤ x ∧ x < b + 2 * k then b + blk k j (x - b) else x

theorem blk_lt (k j y : ℕ) (hy : y < 2 * k) (hj : j ≤ k) : blk k j y < 2 * k := by
  unfold blk
  split_ifs <;> omega

private theorem two_forms (n : ℕ) : ∃ q : ℕ, n = 2 * q ∨ n = 2 * q + 1 :=
  ⟨n / 2, by omega⟩

set_option maxHeartbeats 0 in
theorem blk_succ (k j y : ℕ) (hy : y < 2 * k) (hj : j + 1 ≤ k) :
    blk k (j + 1) y = blk k 1 (blk k j y) := by
  generalize hz : blk k j y = z
  obtain ⟨p, rfl | rfl⟩ := two_forms y <;>
    obtain ⟨q, rfl | rfl⟩ := two_forms z <;>
    unfold blk at hz ⊢ <;>
    split_ifs at hz <;> split_ifs <;> omega

theorem rot_iterate (f : ℕ → ℕ) (b k : ℕ) (hf : ∀ x, f x = rot b k 1 x) (j : ℕ) (hj : j ≤ k)
    (x : ℕ) : f^[j] x = rot b k j x := by
  induction j with
  | zero =>
    change x = rot b k 0 x
    unfold rot blk
    split_ifs <;> omega
  | succ j ih =>
    have hj' : j ≤ k := by omega
    rw [Function.iterate_succ_apply', ih hj', hf]
    by_cases hx : b ≤ x ∧ x < b + 2 * k
    · have hy : x - b < 2 * k := by omega
      have hz := blk_lt k j (x - b) hy hj'
      have hi : b ≤ b + blk k j (x - b) ∧ b + blk k j (x - b) < b + 2 * k := by
        constructor <;> omega
      have hs : b + blk k j (x - b) - b = blk k j (x - b) := by omega
      simpa only [rot, if_pos hx, if_pos hi, hs] using
        congrArg (fun z : ℕ => b + z) (blk_succ k j (x - b) hy hj).symm
    · simp only [rot, if_neg hx]

/-- `k` steps reverse the block. -/
theorem rot_self (b k x : ℕ) :
    rot b k k x = if b ≤ x ∧ x < b + 2 * k then 2 * b + 2 * k - 1 - x else x := by
  unfold rot blk
  split_ifs <;> omega

set_option maxHeartbeats 0 in
theorem natProd_Lw (k : ℕ) (hk : 1 ≤ k) (x : ℕ) : natProd (Lw k) x = rot 0 k 1 x := by
  have step (e z : ℕ) :=
    natProd_sparse _ (pairwise_filter_range (2 * k - 2) (fun i => i % 2 = e) (by
      intro a b ha hb
      simp only [decide_eq_true_eq] at ha hb
      exact ha.trans hb.symm)) z
  simp only [Lw, Lm, natProd_append, natProd_cons, natProd_nil]
  generalize hs : nsw (2 * k - 2) x = s
  generalize ht : natProd ((List.range (2 * k - 2)).filter (fun i => i % 2 = 0)) s = t
  rw [step 0 s] at ht
  rw [step 1 t]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at ht ⊢
  unfold nsw at hs
  unfold rot blk
  obtain ⟨q, rfl | rfl⟩ := two_forms x <;>
    split_ifs at hs <;> subst s <;>
    split_ifs at ht <;> subst t <;>
    split_ifs <;> omega

set_option maxHeartbeats 0 in
theorem natProd_Rw (k : ℕ) (hk : 1 ≤ k) (x : ℕ) : natProd (Rw k) x = rot (2 * k - 1) k 1 x := by
  have step (lo hi e z : ℕ) :=
    natProd_sparse _ (pairwise_filter_range hi (fun i => lo ≤ i ∧ i % 2 = e) (by
      intro a b ha hb
      simp only [decide_eq_true_eq] at ha hb
      exact ha.2.trans hb.2.symm)) z
  simp only [Rw, Rm, natProd_append, natProd_cons, natProd_nil]
  generalize hs : nsw (2 * k - 1) x = s
  generalize ht : natProd
    ((List.range (4 * k - 2)).filter (fun i => 2 * k + 1 ≤ i ∧ i % 2 = 1)) s = t
  rw [step (2 * k + 1) (4 * k - 2) 1 s] at ht
  rw [step (2 * k) (4 * k - 3) 0 t]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at ht ⊢
  unfold nsw at hs
  unfold rot blk
  obtain ⟨q, rfl | rfl⟩ := two_forms x <;>
    split_ifs at hs <;> subst s <;>
    split_ifs at ht <;> subst t <;>
    split_ifs <;> omega

/-! ### The product of the word -/

/-- `w_k = (4k−1, 4k−2, 2k−2, 2k−3, …, 3, 1, 2, 2k−1, 4k−3, 4k−4, …, 2k)`, 0-indexed. -/
def W (k x : ℕ) : ℕ :=
  if x = 0 then 4 * k - 2 else if x = 1 then 4 * k - 3 else if x < 2 * k - 2 then 2 * k - 1 - x
  else if x = 2 * k - 2 then 0 else if x = 2 * k - 1 then 1 else if x = 2 * k then 2 * k - 2
  else if x < 4 * k - 1 then 6 * k - 3 - x else x

set_option maxHeartbeats 0 in
/-- The word multiplies out to `w_k`: it is `R^k s_{2k} s_{2k−1} s_{2k} L^k s_{2k−1}` as a product,
and `L^k`, `R^k` reverse their blocks. -/
theorem natProd_kword (k : ℕ) (hk : 2 ≤ k) (x : ℕ) : natProd (kword k) x = W k x := by
  have hk₁ : 1 ≤ k := by omega
  have hsucc : k - 1 + 1 = k := by omega
  have full (b : ℕ) (f : ℕ → ℕ) (hf : ∀ y, f y = rot b k 1 y) (y : ℕ) :
      f^[k - 1] (f y) = rot b k k y := by
    calc
      f^[k - 1] (f y) = f^[k - 1 + 1] y := (Function.iterate_succ_apply f (k - 1) y).symm
      _ = rot b k k y := by
        rw [hsucc]
        exact rot_iterate f b k hf k (by omega) y
  simp only [kword, natProd_append, natProd_flatten_replicate, natProd_Lm, natProd_Rm,
    natProd_cons, natProd_nil]
  rw [full 0 _ (natProd_Lw k hk₁), full (2 * k - 1) _ (natProd_Rw k hk₁)]
  generalize h1 : nsw (2 * k - 2) x = x1
  generalize h2 : rot 0 k k x1 = x2
  generalize h3 : nsw (2 * k - 1) x2 = x3
  generalize h4 : nsw (2 * k - 2) x3 = x4
  generalize h5 : nsw (2 * k - 1) x4 = x5
  rw [rot_self] at h2 ⊢
  unfold nsw at h1 h3 h4 h5
  unfold W
  split_ifs at h1 <;> split_ifs at h2 <;> split_ifs at h3 <;> split_ifs at h4 <;>
    split_ifs at h5 <;> split_ifs <;> omega

theorem kword_count_eq_aux (m : ℕ) (a : List ℕ) (i : ℕ) :
    (List.replicate m a).flatten.count i = m * a.count i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ]
    change (a ++ (List.replicate m a).flatten).count i = _
    rw [List.count_append, ih, Nat.succ_mul] <;> omega

set_option maxHeartbeats 2000000 in
/-- Every letter `s₁, …, s_{4k−2}` occurs exactly `k` times in the word. -/
theorem kword_count_eq (k : ℕ) (hk : 1 ≤ k) (i : ℕ) :
    (kword k).count i = if i < 4 * k - 2 then k else 0 := by
  have hL : (Lm k).count i = if i < 2 * k - 2 then 1 else 0 := by
    simp only [Lm, List.count_append, count_filter_range, decide_eq_true_eq]
    split_ifs <;> omega
  have hR : (Rm k).count i = if 2 * k ≤ i ∧ i < 4 * k - 2 then 1 else 0 := by
    simp only [Rm, List.count_append, count_filter_range, decide_eq_true_eq]
    split_ifs <;> omega
  simp only [kword, List.count_append, kword_count_eq_aux, Rw, Lw, hR, hL,
    List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> (try simp) <;> omega

theorem kword_isWord (k : ℕ) (hk : 1 ≤ k) : IsWord (4 * k - 1) (kword k) := by
  intro i hi
  have hp : 0 < (kword k).count i := List.count_pos_iff.mpr hi
  rw [kword_count_eq k hk i] at hp
  split_ifs at hp <;> omega

theorem kword_count (k : ℕ) (hk : 1 ≤ k) (i : ℕ) : (kword k).count i ≤ k := by
  rw [kword_count_eq k hk i]
  split_ifs <;> omega

/-- `w_k ∈ S_{4k−1}`, the product of `kword k`. -/
def wk (k : ℕ) : Perm (Fin (4 * k - 1)) := wordProd (4 * k - 1) (kword k)

/-- `w_k` in one-line notation is `W k`. -/
theorem wk_apply (k : ℕ) (hk : 2 ≤ k) (x : Fin (4 * k - 1)) : (wk k x : ℕ) = W k x :=
  (wordProd_val _ _ (kword_isWord k (by omega)) x).trans (natProd_kword k hk x)

/-! ### The pattern: delete the entry `2k − 1` (at position `2k + 1`, 1-indexed) -/

/-- `w′_k = (4k−2, 4k−3, 2k−2, …, 3, 1, 2, 4k−4, …, 2k−1)`, 0-indexed. -/
def W' (k x : ℕ) : ℕ :=
  if x = 0 then 4 * k - 3 else if x = 1 then 4 * k - 4 else if x < 2 * k - 2 then 2 * k - 1 - x
  else if x = 2 * k - 2 then 0 else if x = 2 * k - 1 then 1
  else if x < 4 * k - 2 then 6 * k - 5 - x else x

theorem W'_lt (k x : ℕ) (hx : x < 4 * k - 2) : W' k x < 4 * k - 2 := by
  unfold W'
  split_ifs <;> omega

set_option maxHeartbeats 2000000 in
theorem W'_injective (k x y : ℕ) (hx : x < 4 * k - 2) (hy : y < 4 * k - 2)
    (h : W' k x = W' k y) : x = y := by
  unfold W' at h
  split_ifs at h <;> omega

/-- `w′_k ∈ S_{4k−2}`. -/
noncomputable def wp (k : ℕ) : Perm (Fin (4 * k - 2)) :=
  Equiv.ofBijective (fun x => ⟨W' k x, W'_lt k x x.2⟩)
    (Finite.injective_iff_bijective.mp (fun x y h => Fin.ext (W'_injective k x y x.2 y.2
      (by simpa using congrArg Fin.val h))))

/-- `w′_k` in one-line notation is `W' k`. -/
theorem wp_apply (k : ℕ) (x : Fin (4 * k - 2)) : (wp k x : ℕ) = W' k x := rfl

/-- The positions of `w_k` other than `2k` (0-indexed), in order. -/
def del (k : ℕ) : Fin (4 * k - 2) ↪o Fin (4 * k - 1) :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨if (i : ℕ) < 2 * k then (i : ℕ) else (i : ℕ) + 1, by split_ifs <;> omega⟩)
    (by
      intro i j hij
      change (i : ℕ) < (j : ℕ) at hij
      change (if (i : ℕ) < 2 * k then (i : ℕ) else (i : ℕ) + 1) <
        (if (j : ℕ) < 2 * k then (j : ℕ) else (j : ℕ) + 1)
      split_ifs <;> omega)

theorem del_val (k : ℕ) (i : Fin (4 * k - 2)) :
    (del k i : ℕ) = if (i : ℕ) < 2 * k then (i : ℕ) else (i : ℕ) + 1 := rfl

/-- Deleting position `2k` of `w_k` and standardising gives `w′_k`. -/
theorem W_del (k : ℕ) (hk : 2 ≤ k) (i : ℕ) (hi : i < 4 * k - 2) :
    W k (if i < 2 * k then i else i + 1) = if W' k i < 2 * k - 2 then W' k i else W' k i + 1 := by
  by_cases h : i < 2 * k
  · rw [if_pos h]
    unfold W W'
    split_ifs <;> omega
  · rw [if_neg h]
    have g1 : ¬ (i + 1 = 0) := by omega
    have g2 : ¬ (i + 1 = 1) := by omega
    have g3 : ¬ (i + 1 < 2 * k - 2) := by omega
    have g4 : ¬ (i + 1 = 2 * k - 2) := by omega
    have g5 : ¬ (i + 1 = 2 * k - 1) := by omega
    have g6 : ¬ (i + 1 = 2 * k) := by omega
    have g7 : i + 1 < 4 * k - 1 := by omega
    have f1 : ¬ (i = 0) := by omega
    have f2 : ¬ (i = 1) := by omega
    have f3 : ¬ (i < 2 * k - 2) := by omega
    have f4 : ¬ (i = 2 * k - 2) := by omega
    have f5 : ¬ (i = 2 * k - 1) := by omega
    have f6 : i < 4 * k - 2 := hi
    have hw : W k (i + 1) = 6 * k - 3 - (i + 1) := by
      rw [W, if_neg g1, if_neg g2, if_neg g3, if_neg g4, if_neg g5, if_neg g6, if_pos g7]
    have hp : W' k i = 6 * k - 5 - i := by
      rw [W', if_neg f1, if_neg f2, if_neg f3, if_neg f4, if_neg f5, if_pos f6]
    rw [hw, hp]
    have e : ¬ (6 * k - 5 - i < 2 * k - 2) := by omega
    rw [if_neg e]
    omega

/-- `w′_k` is a pattern of `w_k`. -/
theorem contains_wk_wp (k : ℕ) (hk : 2 ≤ k) : Contains (wk k) (wp k) := by
  refine ⟨del k, ?_⟩
  intro i j
  simp only [Fin.lt_def, wk_apply k hk, wp_apply, del_val,
    W_del k hk i i.2, W_del k hk j j.2]
  split_ifs <;> omega

/-! ### Counting inversions -/

/-- A pattern `p` of `σ` (positions `f`) has at least two inversions fewer than `σ` when positions
`a < b` are each inverted with a position `r` outside the image of `f`. -/
theorem inv_add_two_le {n m : ℕ} (σ : Perm (Fin n)) (p : Perm (Fin m)) (f : Fin m ↪o Fin n)
    (hf : ∀ i j, σ (f i) < σ (f j) ↔ p i < p j) (a b r : Fin n) (hab : a < b) (hbr : b < r)
    (ha : σ r < σ a) (hb : σ r < σ b) (hr : ∀ i, f i ≠ r) : inv p + 2 ≤ inv σ := by
  let I := Finset.univ.filter (fun t : Fin m × Fin m => t.1 < t.2 ∧ p t.2 < p t.1)
  let J := Finset.univ.filter (fun t : Fin n × Fin n => t.1 < t.2 ∧ σ t.2 < σ t.1)
  let e : (Fin m × Fin m) ↪ (Fin n × Fin n) :=
    ⟨fun t => (f t.1, f t.2), by
      intro x y h
      exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))⟩
  have hsub : I.map e ⊆ J := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
    have h : u.1 < u.2 ∧ p u.2 < p u.1 := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.strictMono h.1, (hf _ _).mpr h.2⟩
  have hout (x : Fin n) : (x, r) ∉ I.map e := by
    intro h
    obtain ⟨u, _, he⟩ := Finset.mem_map.mp h
    exact hr u.2 (congrArg Prod.snd he)
  have hnew : (a, r) ∉ insert (b, r) (I.map e) := by
    intro h
    rcases Finset.mem_insert.mp h with he | hm
    · exact (ne_of_lt hab) (congrArg Prod.fst he)
    · exact hout a hm
  have hs : insert (a, r) (insert (b, r) (I.map e)) ⊆ J := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.trans hbr, ha⟩
    · rcases Finset.mem_insert.mp ht with rfl | ht
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr, hb⟩
      · exact hsub ht
  change I.card + 2 ≤ J.card
  simpa only [Finset.card_insert_of_notMem hnew, Finset.card_insert_of_notMem (hout b),
    Finset.card_map] using Finset.card_le_card hs

/-- The number of pairs `i < j` in `Fin N`, doubled. -/
theorem card_lt_pairs (N : ℕ) :
    2 * (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)).card = N * (N - 1) := by
  let L := Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
  let T := L.map (Equiv.prodComm (Fin N) (Fin N)).toEmbedding
  let d : Fin N ↪ (Fin N × Fin N) :=
    ⟨fun i => (i, i), fun _ _ h => congrArg Prod.fst h⟩
  let D := (Finset.univ : Finset (Fin N)).map d
  have memL (t : Fin N × Fin N) : t ∈ L ↔ t.1 < t.2 := by simp [L]
  have memT (t : Fin N × Fin N) : t ∈ T ↔ t.2 < t.1 := by
    constructor
    · intro ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
      exact (memL u).mp hu
    · intro h
      exact Finset.mem_map.mpr ⟨(t.2, t.1), (memL _).mpr h, rfl⟩
  have memD (t : Fin N × Fin N) : t ∈ D ↔ t.1 = t.2 := by
    constructor
    · intro ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
      rfl
    · intro h
      exact Finset.mem_map.mpr ⟨t.1, Finset.mem_univ _, Prod.ext rfl h⟩
  have hLT : Disjoint L T := by
    apply Finset.disjoint_left.mpr
    intro t hl ht
    exact lt_asymm ((memL t).mp hl) ((memT t).mp ht)
  have hD : Disjoint (L ∪ T) D := by
    apply Finset.disjoint_left.mpr
    intro t ht hd
    have he := (memD t).mp hd
    rcases Finset.mem_union.mp ht with hl | hr
    · exact (ne_of_lt ((memL t).mp hl)) he
    · exact (ne_of_lt ((memT t).mp hr)) he.symm
  have hall : (L ∪ T) ∪ D = Finset.univ := by
    apply Finset.ext
    intro t
    simp only [Finset.mem_union, memL, memT, memD, Finset.mem_univ, iff_true]
    rcases lt_trichotomy t.1 t.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have he := congrArg Finset.card hall
  rw [Finset.card_union_of_disjoint hD, Finset.card_union_of_disjoint hLT] at he
  simp only [T, D, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at he
  change 2 * L.card = N * (N - 1)
  rw [Nat.mul_sub, Nat.mul_one]
  omega

/-- If every non-inverted pair `i < j` of `σ` lies in `S`, then `N (N − 1) ≤ 2 inv σ + 2 |S|`. -/
theorem inv_lower_of_noninv_subset {N : ℕ} (σ : Perm (Fin N)) (S : Finset (Fin N × Fin N))
    (hS : ∀ i j : Fin N, i < j → σ i < σ j → (i, j) ∈ S) : N * (N - 1) ≤ 2 * inv σ + 2 * S.card := by
  let T := Finset.univ.filter (fun t : Fin N × Fin N => t.1 < t.2)
  let I := Finset.univ.filter (fun t : Fin N × Fin N => t.1 < t.2 ∧ σ t.2 < σ t.1)
  have hsub : T ⊆ I ∪ S := by
    rintro ⟨i, j⟩ ht
    have hij : i < j := (Finset.mem_filter.mp ht).2
    apply Finset.mem_union.mpr
    rcases lt_trichotomy (σ j) (σ i) with h | h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, h⟩)
    · exact ((ne_of_lt hij) (σ.injective h).symm).elim
    · exact Or.inr (hS i j hij h)
  have hu : T.card ≤ I.card + S.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have ht : 2 * T.card = N * (N - 1) := card_lt_pairs N
  change N * (N - 1) ≤ 2 * I.card + 2 * S.card
  omega

/-- The pairs `(i, j)` with `a ≤ i < b ≤ j < N` (as values). -/
theorem card_rect_le (N a b : ℕ) :
    (Finset.univ.filter (fun p : Fin N × Fin N => a ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < b ∧ b ≤ (p.2 : ℕ))).card
      ≤ (b - a) * (N - b) := by
  let R := Finset.univ.filter (fun p : Fin N × Fin N =>
    a ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < b ∧ b ≤ (p.2 : ℕ))
  let e : (Fin N × Fin N) ↪ (ℕ × ℕ) :=
    ⟨fun p => (p.1.val, p.2.val), by
      intro x y h
      exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))⟩
  have hsub : R.map e ⊆ (Finset.Ico a b) ×ˢ (Finset.Ico b N) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨h₁, h₂, h₃⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h₁, h₂⟩,
      Finset.mem_Ico.mpr ⟨h₃, p.2.isLt⟩⟩
  change R.card ≤ (b - a) * (N - b)
  simpa only [Finset.card_map, Finset.card_product, Nat.card_Ico] using Finset.card_le_card hsub

set_option maxHeartbeats 2000000 in
/-- The non-inverted pairs `i < j` of `w′_k` are the pairs with `2 ≤ i < 2k ≤ j` and the pair
`(2k − 2, 2k − 1)`. -/
theorem wp_noninv (k : ℕ) (hk : 2 ≤ k) (i j : Fin (4 * k - 2)) (hij : i < j) (h : wp k i < wp k j) :
    ((i : ℕ) = 2 * k - 2 ∧ (j : ℕ) = 2 * k - 1) ∨ (2 ≤ (i : ℕ) ∧ (i : ℕ) < 2 * k ∧ 2 * k ≤ (j : ℕ)) := by
  have hi := i.isLt
  have hj := j.isLt
  change (i : ℕ) < (j : ℕ) at hij
  simp only [Fin.lt_def, wp_apply, W'] at h
  split_ifs at h <;> omega

/-- `inv w′_k ≥ 4k² − 2k − 2`. -/
theorem inv_wp (k : ℕ) (hk : 2 ≤ k) : 4 * k * k - 2 * k - 2 ≤ inv (wp k) := by
  suffices h : (4 * k - 2) * (4 * k - 2 - 1) ≤
      2 * inv (wp k) + 2 * ((2 * k - 2) * (4 * k - 2 - 2 * k) + 1) by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
    simp only [show 4 * (m + 2) - 2 = 4 * m + 6 by omega,
      show 4 * m + 6 - 1 = 4 * m + 5 by omega,
      show 2 * (m + 2) - 2 = 2 * m + 2 by omega,
      show 4 * m + 6 - 2 * (m + 2) = 2 * m + 2 by omega] at h
    suffices h' : 4 * (m + 2) * (m + 2) ≤ inv (wp (m + 2)) + 2 * (m + 2) + 2 by omega
    nlinarith only [h]
  let a : Fin (4 * k - 2) := ⟨2 * k - 2, by omega⟩
  let b : Fin (4 * k - 2) := ⟨2 * k - 1, by omega⟩
  let R := Finset.univ.filter (fun t : Fin (4 * k - 2) × Fin (4 * k - 2) =>
    2 ≤ (t.1 : ℕ) ∧ (t.1 : ℕ) < 2 * k ∧ 2 * k ≤ (t.2 : ℕ))
  have h := inv_lower_of_noninv_subset (wp k) (insert (a, b) R) (by
    intro i j hij hp
    apply Finset.mem_insert.mpr
    rcases wp_noninv k hk i j hij hp with ⟨hi, hj⟩ | hr
    · exact Or.inl (Prod.ext (Fin.ext hi) (Fin.ext hj))
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))
  have hpoint := Finset.card_insert_le (a, b) R
  have hrect : R.card ≤ (2 * k - 2) * (4 * k - 2 - 2 * k) := card_rect_le (4 * k - 2) 2 (2 * k)
  omega

/-- `inv w_k ≥ 4k² − 2k`: the inversions of `w′_k`, and the entry `2k − 1` against `4k − 1` and
`4k − 2`. -/
theorem inv_wk (k : ℕ) (hk : 2 ≤ k) : 4 * k * k - 2 * k ≤ inv (wk k) := by
  have hval (i : Fin (4 * k - 2)) :
      (wk k (del k i) : ℕ) =
        if (wp k i : ℕ) < 2 * k - 2 then (wp k i : ℕ) else (wp k i : ℕ) + 1 := by
    rw [wk_apply k hk, del_val, wp_apply]
    exact W_del k hk (i : ℕ) i.isLt
  have hf (i j : Fin (4 * k - 2)) : wk k (del k i) < wk k (del k j) ↔ wp k i < wp k j := by
    simp only [Fin.lt_def, hval]
    split_ifs <;> omega
  let a : Fin (4 * k - 1) := ⟨0, by omega⟩
  let b : Fin (4 * k - 1) := ⟨1, by omega⟩
  let r : Fin (4 * k - 1) := ⟨2 * k, by omega⟩
  have hr (i : Fin (4 * k - 2)) : del k i ≠ r := by
    intro he
    have h : (del k i : ℕ) = 2 * k := congrArg Fin.val he
    rw [del_val] at h
    split_ifs at h <;> omega
  have hwr : W k (2 * k) = 2 * k - 2 := by
    unfold W
    split_ifs <;> omega
  have hbig (t : Fin (4 * k - 1)) (ht : (t : ℕ) ≤ 1) : wk k r < wk k t := by
    simp only [Fin.lt_def, wk_apply k hk]
    change W k (2 * k) < W k (t : ℕ)
    rw [hwr]
    unfold W
    split_ifs <;> omega
  have h := inv_add_two_le (wk k) (wp k) (del k) hf a b r
    (by change (0 : ℕ) < 1; decide) (by change 1 < 2 * k; omega)
    (hbig a (Nat.zero_le _)) (hbig b le_rfl) hr
  have hl := inv_wp k hk
  omega

theorem length_le_of_count_le (d k : ℕ) (a : List ℕ) (ha : ∀ i ∈ a, i < d)
    (hc : ∀ i, a.count i ≤ k) : a.length ≤ d * k := by
  calc
    a.length = ∑ i ∈ Finset.range d, a.count i := length_eq_sum_count d a ha
    _ ≤ ∑ _i ∈ Finset.range d, k := Finset.sum_le_sum (fun i _ => hc i)
    _ = d * k := by simp [nsmul_eq_mul]

/-! ### Conclusion -/

/-- `w_k` is weak `k`-boolean: `kword k` is a reduced word for it using each letter at most `k`
times. -/
theorem weakBoolean_wk (k : ℕ) (hk : 2 ≤ k) : WeakBoolean k (4 * k - 1) (wk k) := by
  have hw := kword_isWord k (by omega)
  have hc := kword_count k (by omega)
  refine ⟨kword k, ⟨hw, rfl, ?_⟩, hc⟩
  intro b _ hb
  calc
    (kword k).length ≤ (4 * k - 2) * k :=
      length_le_of_count_le (4 * k - 2) k (kword k) (fun i hi => by
        have h := hw i hi
        omega) hc
    _ = 4 * k * k - 2 * k := Nat.sub_mul _ _ _
    _ ≤ inv (wk k) := inv_wk k hk
    _ ≤ b.length := by simpa only [hb] using inv_wordProd_le (4 * k - 1) b

/-- `w′_k` is not weak `k`-boolean for `k ≥ 3`: it has at least `4k² − 2k − 2` inversions, more
than the `k (4k − 3)` letters a word over `s₁, …, s_{4k−3}` using each letter at most `k` times can
have. -/
theorem not_weakBoolean_wp (k : ℕ) (hk : 3 ≤ k) : ¬ WeakBoolean k (4 * k - 2) (wp k) := by
  rintro ⟨a, ⟨ha, hp, _⟩, hc⟩
  have hu := length_le_of_count_le (4 * k - 3) k a (fun i hi => by
    have h := ha i hi
    omega) hc
  rw [Nat.sub_mul] at hu
  have hl := inv_wordProd_le (4 * k - 2) a
  rw [hp] at hl
  have hv := inv_wp k (by omega)
  have hm := Nat.mul_le_mul_right k (show 3 ≤ 4 * k by omega)
  omega

/-- For every `k ≥ 3`, weak `k`-booleanness is not a pattern avoidance condition. -/
theorem not_isPatternAvoidanceCondition (k : ℕ) (hk : 3 ≤ k) :
    ¬ IsPatternAvoidanceCondition (fun n w => WeakBoolean k n w) := fun h =>
  not_weakBoolean_wp k hk
    (closed_of_isPatternAvoidanceCondition h (weakBoolean_wk k (by omega))
      (contains_wk_wp k (by omega)))

/-- Conjecture 5.5 fails for every `k ≥ 3`: no such `k` has weak `k`-booleanness a pattern
avoidance condition. -/
theorem not_conjecture55_forall :
    ∀ k, 3 ≤ k → ¬ IsPatternAvoidanceCondition (fun n w => WeakBoolean k n w) :=
  not_isPatternAvoidanceCondition

end Hlavinka55
