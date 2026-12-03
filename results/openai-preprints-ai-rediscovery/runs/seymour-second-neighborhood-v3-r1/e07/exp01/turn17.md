```lean
namespace Problem
namespace PivotColumnRefit

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

def Strict (N : Matrix V V ℚ) : Prop :=
  ∃ x : V → ℚ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (N *ᵥ x) i

def NoBoundary (N : Matrix V V ℚ) : Prop :=
  ∀ x : V → ℚ, (∀ i, 0 ≤ x i) → (∃ i, x i = 0) →
    ¬ (∀ i, 0 < (N *ᵥ x) i)

private theorem reflect (N : Matrix V V ℚ) (hn : NoBoundary N) (hs : Strict N)
    (z : V → ℚ) (hz : ∀ i, 0 ≤ (N *ᵥ z) i) : ∀ i, 0 ≤ z i := by
  obtain ⟨x, hx, hg⟩ := hs
  intro i
  by_contra! hi
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.univ : Finset V)
    (fun k => z k / x k) ⟨i, Finset.mem_univ _⟩
  let a := z j / x j
  have ha (k : V) : a ≤ z k / x k := hj k (Finset.mem_univ _)
  have han : a < 0 := (ha i).trans_lt (div_neg_of_neg_of_pos hi (hx i))
  apply hn (z - a • x)
  · intro k
    exact sub_nonneg.mpr ((le_div_iff₀ (hx k)).mp (ha k))
  · refine ⟨j, ?_⟩
    change z j - (z j / x j) * x j = 0
    rw [div_mul_cancel₀ _ (hx j).ne', sub_self]
  · intro k
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos han (hg k)).trans_le (hz k))

private theorem pivot (N : Matrix V V ℚ) (hn : NoBoundary N)
    (v : V) (D f : ℚ) (Z A e g : V → ℚ)
    (hp : 0 < Z v) (he : ∀ i, 0 ≤ e i) (hg : ∀ i, 0 < g i)
    (hZ : N *ᵥ Z = D • e) (hA : N *ᵥ A = g - f • e) :
    Strict N ↔ 0 < D ∧ (∀ i, 0 ≤ Z i) ∧ ∀ i, Z i = 0 → 0 < A i := by
  let w := A + (f / D) • Z
  have hw (hd : D ≠ 0) : N *ᵥ w = g := by
    change N *ᵥ (A + (f / D) • Z) = g
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hA, hZ, smul_smul,
      div_mul_cancel₀ _ hd, sub_add_cancel]
  have hwzero (i : V) (hi : Z i = 0) : w i = A i := by
    change A i + (f / D) * Z i = A i
    rw [hi, mul_zero, add_zero]
  constructor
  · intro hs
    have hd : 0 < D := by
      by_contra! h
      have hh := reflect N hn hs (-Z) (fun i => by
        rw [Matrix.mulVec_neg, hZ]
        exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h (he i))) v
      exact (not_lt_of_ge hh) (neg_neg_of_pos hp)
    have hgw (i : V) : 0 < (N *ᵥ w) i := by rw [hw hd.ne']; exact hg i
    have hnn := reflect N hn hs w (fun i => (hgw i).le)
    refine ⟨hd, reflect N hn hs Z (fun i => ?_), fun i hi => ?_⟩
    · rw [hZ]
      exact mul_nonneg hd.le (he i)
    · rw [← hwzero i hi]
      by_contra! h
      exact hn w hnn ⟨i, le_antisymm h (hnn i)⟩ hgw
  · rintro ⟨hd, hz, hzero⟩
    let need (i : V) := max (0 : ℚ) ((1 - w i) / Z i)
    let t := ∑ i, need i
    have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => le_max_left _ _
    have hti (i : V) : (1 - w i) / Z i ≤ t :=
      (le_max_right _ _).trans (Finset.single_le_sum (f := need)
        (fun k _ => le_max_left _ _) (Finset.mem_univ i))
    refine ⟨w + t • Z, fun i => ?_, fun i => ?_⟩
    · change 0 < w i + t * Z i
      rcases (hz i).eq_or_lt with hi | hi
      · rw [← hi, mul_zero, add_zero, hwzero i hi.symm]
        exact hzero i hi.symm
      · linarith only [(div_le_iff₀ hi).mp (hti i)]
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hw hd.ne', hZ]
      exact add_pos_of_pos_of_nonneg (hg i) (mul_nonneg ht (mul_nonneg hd.le (he i)))

-- All quantities use the old inverse. K and the promotion coefficient c
-- enter only in D; even on a zero of Z, the tie test does not use either.
theorem positive_entry_test (M B N : Matrix V V ℚ) (hMB : M * B = 1)
    (hn : NoBoundary N) (u v : V) (K L : V → ℚ) (c : ℚ)
    (hb : 0 < B v u)
    (act : ∀ z : V → ℚ, N *ᵥ z =
      M *ᵥ z + (c * z v - K ⬝ᵥ z) • Pi.single u 1 - z v • L) :
    let a := B *ᵥ Pi.single u 1
    let m := B *ᵥ L
    let x := B *ᵥ (fun _ => (1 : ℚ))
    let b := a v
    let Z := (1 - m v) • a + b • m
    let D := 1 - m v + b*c - K ⬝ᵥ Z
    Strict N ↔ 0 < D ∧ (∀ i, 0 ≤ Z i) ∧
      ∀ i, Z i = 0 → x v * a i < b * x i := by
  let e : V → ℚ := Pi.single u 1
  let o : V → ℚ := fun _ => 1
  let a := B *ᵥ e
  let m := B *ᵥ L
  let x := B *ᵥ o
  let b := a v
  let Z := (1 - m v) • a + b • m
  let D := 1 - m v + b*c - K ⬝ᵥ Z
  let A := b • x - x v • a
  change Strict N ↔ 0 < D ∧ (∀ i, 0 ≤ Z i) ∧ ∀ i, Z i = 0 → x v * a i < b * x i
  have hMa : M *ᵥ a = e := by
    simp only [a, Matrix.mulVec_mulVec, hMB, Matrix.one_mulVec]
  have hMm : M *ᵥ m = L := by
    simp only [m, Matrix.mulVec_mulVec, hMB, Matrix.one_mulVec]
  have hMx : M *ᵥ x = o := by
    simp only [x, Matrix.mulVec_mulVec, hMB, Matrix.one_mulVec]
  have hbp : 0 < b := by
    change 0 < B v ⬝ᵥ Pi.single u (1 : ℚ)
    rwa [dotProduct_single, mul_one]
  have hZv : Z v = b := by
    change (1 - m v) * b + b * m v = b
    ring
  have hAv : A v = 0 := by
    change b * x v - x v * b = 0
    ring
  have hNZ : N *ᵥ Z = D • e := by
    rw [act, hZv]
    have hmz : M *ᵥ Z = (1 - m v) • e + b • L := by
      simp only [Z, Matrix.mulVec_add, Matrix.mulVec_smul, hMa, hMm]
    rw [hmz]
    ext i
    change (1-m v)*e i + b*L i + (c*b-K ⬝ᵥ Z)*e i - b*L i =
      (1-m v+b*c-K ⬝ᵥ Z)*e i
    ring
  have hNA : N *ᵥ A = b • o - (x v + K ⬝ᵥ A) • e := by
    rw [act, hAv]
    have hma : M *ᵥ A = b • o - x v • e := by
      simp only [A, Matrix.mulVec_sub, Matrix.mulVec_smul, hMx, hMa]
    rw [hma]
    ext i
    change b*o i - x v*e i + (c*0-K ⬝ᵥ A)*e i - 0*L i =
      b*o i - (x v + K ⬝ᵥ A)*e i
    ring
  have he (i : V) : 0 ≤ e i := by
    by_cases h : i = u <;> simp [e, h]
  have hg (i : V) : 0 < (b • o) i := by
    change 0 < b * 1
    simpa using hbp
  have ht := pivot N hn v D (x v + K ⬝ᵥ A) Z A e (b • o) (hZv ▸ hbp) he hg hNZ hNA
  simpa only [A, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_pos] using ht

end PivotColumnRefit
end Problem
```
