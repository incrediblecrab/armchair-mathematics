import Mathlib

/-!
# Two-target sector selection, arXiv:2612.18264, Section VIII-B: definitions

Package header. R. Adhikari, M. T. Quintino and M. Studziński, *Optimal quantum circuits for multi-copy unitary
complex conjugation*, arXiv:2612.18264, Section VIII-B asks, for two targets (ℓ = 2), to "identify the optimal pair
for 1 ≤ k ≤ d − 2". This module holds the coordinates q_λ^(2), q_λ^(1,1) of the paper's Eq. (37) (Weyl-product and
hook-content encodings, cross-checked for d ≤ 6), a partition generator with a completeness proof, and the seven
partitions of 5. `QitSectorPair/Pair.lean` proves Theorems C and D.

The paper's Theorem 8 is used as given and is not proved here: `FsG` in `Pair.lean` is the square of the right side
of the paper's simplex programme, Eq. (38), and the identity F_opt(d, k, 2) = max FsG (equivalently the reciprocal
programme, Eq. (39)) is the paper's Theorem 8, not formalized. "Optimal" in this package therefore means optimal for
Eq. (38)/(39) as written. The proofs are those compiled in the repository's Lean sandbox on December 19, 2026
(run 50567228604); only these header comments and the split into modules are new.
-/

/-!
# Two-target sector coordinates of arXiv:2612.18264 (Adhikari, Quintino, Studziński), Section VIII-B

Formalized by Claude Opus 5.5 (December 19, 2026). All definitions are rational and computable;
finite cases are checked by `decide +kernel` on a Bool checker whose soundness is proved here.

Conventions (ℓ = 2 targets, local dimension d, D = d²):
* A partition with at most `d` rows is a length-`d` weakly decreasing list of naturals (trailing zeros allowed).
* `weylDim d λ = Π_{0 ≤ i < j < d} (λ_i − λ_j + j − i)/(j − i)` (Weyl dimension, = hook-content formula).
* For β = (2): `s2 d λ = Σ m_α` over α = λ − e_i − e_j (i ≤ j) that are partitions and with λ/α a horizontal strip
  (λ_{t+1} ≤ α_t for all t). For β = (1,1): the same with λ/α a vertical strip (λ_t − α_t ≤ 1 for all t).
  Each such α arises from exactly one pair i ≤ j, so each α is counted once.
* `q2 d λ = m_(2) s_{λ,(2)} / (D² m_λ)` and `q11 d λ = m_(1,1) s_{λ,(1,1)} / (D² m_λ)` (Eq. (37), f^β = 1),
  with m_(2) = d(d+1)/2, m_(1,1) = d(d−1)/2.
-/

namespace QIT

/-- `ent l i` is λ_i (0-indexed), and 0 past the end of the list. -/
def ent (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

/-- λ is a partition of `N` with at most `d` rows: a length-`d` weakly decreasing list of naturals summing to `N`. -/
def IsPart (d N : ℕ) (l : List ℕ) : Prop :=
  l.length = d ∧ l.Pairwise (· ≥ ·) ∧ l.sum = N

/-- Weyl dimension `m_λ(d) = Π_{0 ≤ i < j < d} (λ_i − λ_j + j − i)/(j − i)`. -/
def weylDim (d : ℕ) (l : List ℕ) : ℚ :=
  ((List.range d).map fun i =>
    (((List.range d).filter fun j => decide (i < j)).map fun j =>
      ((ent l i : ℚ) - (ent l j : ℚ) + (j : ℚ) - (i : ℚ)) / ((j : ℚ) - (i : ℚ))).prod).prod

/-- All pairs `(i, j)` with `i ≤ j < d`. -/
def pairsLE (d : ℕ) : List (ℕ × ℕ) :=
  (List.range d).flatMap fun i => ((List.range d).filter fun j => decide (i ≤ j)).map fun j => (i, j)

/-- `α = λ − e_i − e_j` as a length-`d` list (truncated subtraction; `fits` guards it). -/
def sub2 (d : ℕ) (l : List ℕ) (i j : ℕ) : List ℕ :=
  (List.range d).map fun t => ent l t - (if t = i then 1 else 0) - (if t = j then 1 else 0)

/-- Removing `e_i + e_j` from λ leaves all entries nonnegative. -/
def fits (d : ℕ) (l : List ℕ) (i j : ℕ) : Bool :=
  (List.range d).all fun t => decide ((if t = i then 1 else 0) + (if t = j then 1 else 0) ≤ ent l t)

/-- α is weakly decreasing (a partition). -/
def antiB (d : ℕ) (a : List ℕ) : Bool :=
  (List.range (d - 1)).all fun t => decide (ent a (t + 1) ≤ ent a t)

/-- λ/α is a horizontal strip: λ_{t+1} ≤ α_t for all t. -/
def horiz (d : ℕ) (l a : List ℕ) : Bool :=
  (List.range (d - 1)).all fun t => decide (ent l (t + 1) ≤ ent a t)

/-- λ/α is a vertical strip: λ_t − α_t ≤ 1 for all t. -/
def vert (d : ℕ) (l a : List ℕ) : Bool :=
  (List.range d).all fun t => decide (ent l t ≤ ent a t + 1)

/-- `s_{λ,(2)} = Σ m_α` over partitions α = λ − e_i − e_j (i ≤ j) with λ/α a horizontal strip. -/
def s2 (d : ℕ) (l : List ℕ) : ℚ :=
  ((pairsLE d).map fun p =>
    if fits d l p.1 p.2 && antiB d (sub2 d l p.1 p.2) && horiz d l (sub2 d l p.1 p.2)
    then weylDim d (sub2 d l p.1 p.2) else 0).sum

/-- `s_{λ,(1,1)} = Σ m_α` over partitions α = λ − e_i − e_j (i ≤ j) with λ/α a vertical strip. -/
def s11 (d : ℕ) (l : List ℕ) : ℚ :=
  ((pairsLE d).map fun p =>
    if fits d l p.1 p.2 && antiB d (sub2 d l p.1 p.2) && vert d l (sub2 d l p.1 p.2)
    then weylDim d (sub2 d l p.1 p.2) else 0).sum

/-- `m_(2) = d(d+1)/2`. -/
def m2 (d : ℕ) : ℚ := (d : ℚ) * ((d : ℚ) + 1) / 2
/-- `m_(1,1) = d(d−1)/2`. -/
def m11 (d : ℕ) : ℚ := (d : ℚ) * ((d : ℚ) - 1) / 2
/-- `D = d²` (ℓ = 2). -/
def Dim (d : ℕ) : ℚ := (d : ℚ) * (d : ℚ)

/-- Eq. (37): `q_λ^(2) = m_(2) s_{λ,(2)} / (D² m_λ)`. -/
def q2 (d : ℕ) (l : List ℕ) : ℚ := m2 d * s2 d l / (Dim d * Dim d * weylDim d l)
/-- Eq. (37): `q_λ^(1,1) = m_(1,1) s_{λ,(1,1)} / (D² m_λ)`. -/
def q11 (d : ℕ) (l : List ℕ) : ℚ := m11 d * s11 d l / (Dim d * Dim d * weylDim d l)

/-! ### Generator of all partitions, with a completeness proof -/

/-- `gen len n m`: length-`len` weakly decreasing lists with entries `≤ m` summing to `n`. -/
def gen : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | len + 1, n, m => (List.range (min n m + 1)).flatMap fun p => (gen len (n - p) p).map fun t => p :: t

theorem mem_gen : ∀ (l : List ℕ) (n m : ℕ), l.Pairwise (· ≥ ·) → (∀ x ∈ l, x ≤ m) → l.sum = n →
    l ∈ gen l.length n m
  | [], n, m, _, _, hs => by
      simp only [List.sum_nil] at hs
      subst hs
      simp [gen]
  | x :: xs, n, m, hp, hm, hs => by
      rw [List.pairwise_cons] at hp
      rw [List.sum_cons] at hs
      have hx : x ≤ m := hm x (by simp)
      show x :: xs ∈ (List.range (min n m + 1)).flatMap fun p => (gen xs.length (n - p) p).map fun t => p :: t
      rw [List.mem_flatMap]
      exact ⟨x, List.mem_range.2 (by omega),
        List.mem_map.2 ⟨xs, mem_gen xs (n - x) x hp.2 (fun y hy => hp.1 y hy) (by omega), rfl⟩⟩

theorem le_sum_of_mem' : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum
  | [], _, h => by simp at h
  | y :: ys, x, h => by
      rw [List.sum_cons]
      rcases List.mem_cons.1 h with h | h
      · omega
      · have := le_sum_of_mem' ys x h
        omega

/-- Every partition of `N` with at most `d` rows is produced by the generator. -/
theorem mem_gen_of_isPart {d N : ℕ} {l : List ℕ} (h : IsPart d N l) : l ∈ gen d N N := by
  obtain ⟨hl, hp, hs⟩ := h
  have := mem_gen l N N hp (fun x hx => by rw [← hs]; exact le_sum_of_mem' l x hx) hs
  rwa [hl] at this

/-! ### Sanity checks of the encoding (they protect against a wrong formula) -/

/-- Weyl dimensions: GL₃ adjoint-type (2,1,0) has dimension 8; (2,2,2) for GL₆ has dimension 175 (hook-content). -/
theorem weylDim_sanity : weylDim 3 [2, 1, 0] = 8 ∧ weylDim 6 [2, 2, 2, 0, 0, 0] = 175 := by decide +kernel

/-- The paper's (6,4,2) coordinates (proof of Theorem 11): (2,2,2) ↦ (7/720, 1/144), (1⁶) ↦ (0, 25/144). -/
theorem q_sanity_642 :
    q2 6 [2, 2, 2, 0, 0, 0] = 7 / 720 ∧ q11 6 [2, 2, 2, 0, 0, 0] = 1 / 144 ∧
    q2 6 [1, 1, 1, 1, 1, 1] = 0 ∧ q11 6 [1, 1, 1, 1, 1, 1] = 25 / 144 := by decide +kernel

/-! ### Hook-content coordinates (paper's Eq. (166)), cross-checked against the Weyl-product coordinates -/

/-- Column length `λ'_j` (0-indexed column `j`). -/
def colLen (l : List ℕ) (j : ℕ) : ℕ := (l.filter fun x => decide (j < x)).length

/-- Hook-content formula, Eq. (166): `m_λ(d) = Π_{(i,j) ∈ λ} (d + j − i)/h_ij`, `h_ij = λ_i − j + λ'_j − i − 1`
(0-indexed rows `i` and columns `j`; the paper's 1-indexed `h_ij = λ_i − j + λ'_j − i + 1`). -/
def hookDim (d : ℕ) (l : List ℕ) : ℚ :=
  ((List.range l.length).map fun (i : ℕ) => ((List.range (ent l i)).map fun (j : ℕ) =>
    ((d : ℚ) + (j : ℚ) - (i : ℚ)) /
      ((ent l i : ℚ) - (j : ℚ) + (colLen l j : ℚ) - (i : ℚ) - 1)).prod).prod

/-- `s_{λ,(2)}` with the hook-content dimension; positions range over the rows of the list `l` itself. -/
def s2H (d : ℕ) (l : List ℕ) : ℚ :=
  ((pairsLE l.length).map fun p =>
    if fits l.length l p.1 p.2 && antiB l.length (sub2 l.length l p.1 p.2) && horiz l.length l (sub2 l.length l p.1 p.2)
    then hookDim d (sub2 l.length l p.1 p.2) else 0).sum

/-- `s_{λ,(1,1)}` with the hook-content dimension. -/
def s11H (d : ℕ) (l : List ℕ) : ℚ :=
  ((pairsLE l.length).map fun p =>
    if fits l.length l p.1 p.2 && antiB l.length (sub2 l.length l p.1 p.2) && vert l.length l (sub2 l.length l p.1 p.2)
    then hookDim d (sub2 l.length l p.1 p.2) else 0).sum

/-- Eq. (37) with Eq. (166): `q_λ^(2)`. -/
def qH2 (d : ℕ) (l : List ℕ) : ℚ := m2 d * s2H d l / (Dim d * Dim d * hookDim d l)
/-- Eq. (37) with Eq. (166): `q_λ^(1,1)`. -/
def qH11 (d : ℕ) (l : List ℕ) : ℚ := m11 d * s11H d l / (Dim d * Dim d * hookDim d l)

/-- Drop zero parts. -/
def trim (l : List ℕ) : List ℕ := l.filter fun x => decide (0 < x)

def crossCheck (D : ℕ) : Bool :=
  (List.range (D + 1)).all fun d => (List.range (2 * d)).all fun N =>
    (!(decide (3 ≤ d) && decide (3 ≤ N)) || (gen d N N).all fun l =>
      decide (qH2 d (trim l) = q2 d l) && decide (qH11 d (trim l) = q11 d l))

theorem crossCheck_true : crossCheck 6 = true := by decide +kernel

/-- Encoding cross-check: for `3 ≤ d ≤ 6`, `3 ≤ N ≤ 2d − 1` and every partition λ of `N` with at most `d` rows,
the hook-content coordinates of λ (zero parts dropped) equal the Weyl-product coordinates. -/
theorem hook_eq_weyl (d N : ℕ) (hd3 : 3 ≤ d) (hd : d ≤ 6) (hN3 : 3 ≤ N) (hN : N ≤ 2 * d - 1)
    (l : List ℕ) (hl : IsPart d N l) : qH2 d (trim l) = q2 d l ∧ qH11 d (trim l) = q11 d l := by
  have h0 : ((List.range (6 + 1)).all fun d => (List.range (2 * d)).all fun N =>
      (!(decide (3 ≤ d) && decide (3 ≤ N)) || (gen d N N).all fun l =>
        decide (qH2 d (trim l) = q2 d l) && decide (qH11 d (trim l) = q11 d l))) = true := crossCheck_true
  have h1 : ((List.range (2 * d)).all fun N =>
      (!(decide (3 ≤ d) && decide (3 ≤ N)) || (gen d N N).all fun l =>
        decide (qH2 d (trim l) = q2 d l) && decide (qH11 d (trim l) = q11 d l))) = true :=
    List.all_eq_true.1 h0 d (List.mem_range.2 (by omega))
  have h2 : (!(decide (3 ≤ d) && decide (3 ≤ N)) || (gen d N N).all fun l =>
      decide (qH2 d (trim l) = q2 d l) && decide (qH11 d (trim l) = q11 d l)) = true :=
    List.all_eq_true.1 h1 N (List.mem_range.2 (by omega))
  rw [decide_eq_true hd3, decide_eq_true hN3] at h2
  have hc : ((gen d N N).all fun l =>
      decide (qH2 d (trim l) = q2 d l) && decide (qH11 d (trim l) = q11 d l)) = true := by simpa using h2
  have := List.all_eq_true.1 hc l (mem_gen_of_isPart hl)
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using this

/-! ### Partitions as lists of positive parts, and the seven partitions of 5 -/

/-- λ is a partition of `N` with at most `d` rows, written as its positive parts in weakly decreasing order. -/
def IsPartH (d N : ℕ) (l : List ℕ) : Prop :=
  l.length ≤ d ∧ l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = N

/-- `genP f n m`: lists of at most `f` positive weakly decreasing parts, each `≤ m`, summing to `n`. -/
def genP : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, m => if n = 0 then [[]] else
      (List.range (min n m)).flatMap fun p => (genP f (n - (p + 1)) (p + 1)).map fun t => (p + 1) :: t

theorem mem_genP : ∀ (l : List ℕ) (f n m : ℕ), l.length ≤ f → l.Pairwise (· ≥ ·) → (∀ x ∈ l, 0 < x) →
    (∀ x ∈ l, x ≤ m) → l.sum = n → l ∈ genP f n m
  | [], f, n, m, _, _, _, _, hs => by
      simp only [List.sum_nil] at hs
      subst hs
      cases f <;> simp [genP]
  | x :: xs, f, n, m, hf, hp, hpos, hm, hs => by
      rw [List.pairwise_cons] at hp
      rw [List.sum_cons] at hs
      have hx0 : 0 < x := hpos x (by simp)
      have hxm : x ≤ m := hm x (by simp)
      have hlen : xs.length + 1 ≤ f := by simpa using hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have hn : n ≠ 0 := by omega
      show x :: xs ∈ (if n = 0 then [[]] else
        (List.range (min n m)).flatMap fun p => (genP g (n - (p + 1)) (p + 1)).map fun t => (p + 1) :: t)
      rw [if_neg hn, List.mem_flatMap]
      refine ⟨x - 1, List.mem_range.2 (by omega), List.mem_map.2 ⟨xs, ?_, ?_⟩⟩
      · have hx1 : x - 1 + 1 = x := by omega
        rw [hx1]
        exact mem_genP xs g (n - x) x (by omega) hp.2 (fun y hy => hpos y (by simp [hy]))
          (fun y hy => hp.1 y hy) (by omega)
      · have hx1 : x - 1 + 1 = x := by omega
        rw [hx1]

theorem length_le_sum : ∀ (l : List ℕ), (∀ x ∈ l, 0 < x) → l.length ≤ l.sum
  | [], _ => by simp
  | x :: xs, h => by
      have := length_le_sum xs (fun y hy => h y (by simp [hy]))
      have hx := h x (by simp)
      simp only [List.length_cons, List.sum_cons]
      omega

/-- The seven partitions of 5. -/
def parts5 : List (List ℕ) := [[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]]

theorem genP_555_sub : ∀ l ∈ genP 5 5 5, l ∈ parts5 := by decide +kernel

/-- `parts5` is exactly the set of partitions of 5 with at most 100 rows, without repetition. -/
theorem parts5_spec : (∀ l, IsPartH 100 5 l ↔ l ∈ parts5) ∧ parts5.Nodup := by
  refine ⟨fun l => ⟨fun h => ?_, fun h => ?_⟩, by decide⟩
  · obtain ⟨_, hp, hpos, hs⟩ := h
    have hlen : l.length ≤ 5 := by have := length_le_sum l hpos; omega
    exact genP_555_sub l (mem_genP l 5 5 5 hlen hp hpos
      (fun x hx => by rw [← hs]; exact le_sum_of_mem' l x hx) hs)
  · have key : ∀ l ∈ parts5, IsPartH 100 5 l := by
      intro l hl
      simp only [parts5, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (unfold IsPartH; decide)
    exact key l h


end QIT
