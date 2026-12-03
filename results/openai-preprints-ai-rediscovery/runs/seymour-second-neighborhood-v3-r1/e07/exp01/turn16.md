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

-- For b = B[v,u] > 0, use the scaled inverse column Z. Only coordinates
-- where this column vanishes need a second sign test. The singular case
-- is included: the column still satisfies N Z = D e_u and Z[v] = b.
theorem pivot_test (N : Matrix V V ℚ) (hn : NoBoundary N)
    (u v : V) (D : ℚ) (Z w : V → ℚ) (hp : 0 < Z v)
    (hZ : N *ᵥ Z = D • Pi.single u 1)
    (hw : D ≠ 0 → N *ᵥ w = fun _ => 1) :
    Strict N ↔ 0 < D ∧ (∀ i, 0 ≤ Z i) ∧ ∀ i, Z i = 0 → 0 < w i := by
  have he (i : V) : 0 ≤ (Pi.single u (1 : ℚ)) i := by
    by_cases h : i = u <;> simp [Pi.single_apply, h, Ne.symm h]
  constructor
  · intro hs
    have hd : 0 < D := by
      by_contra! hd
      have hh := reflect N hn hs (-Z) (fun i => by
        rw [Matrix.mulVec_neg, hZ]
        exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hd (he i))) v
      exact (not_lt_of_ge hh) (neg_neg_of_pos hp)
    have hg (i : V) : 0 < (N *ᵥ w) i := by rw [hw hd.ne']; exact one_pos
    have hnw := reflect N hn hs w (fun i => (hg i).le)
    refine ⟨hd, reflect N hn hs Z (fun i => ?_), fun i _ => ?_⟩
    · rw [hZ]
      exact mul_nonneg hd.le (he i)
    · by_contra! h
      exact hn w hnw ⟨i, le_antisymm h (hnw i)⟩ hg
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
      · rw [← hi, mul_zero, add_zero]
        exact hzero i hi.symm
      · linarith only [(div_le_iff₀ hi).mp (hti i)]
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hw hd.ne', hZ]
      exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht (mul_nonneg hd.le (he i)))

-- Division-free identity yielding that column for arbitrary K,L.
theorem scaled_column (M B N : Matrix V V ℚ) (hMB : M * B = 1)
    (u v : V) (K L : V → ℚ) (c : ℚ)
    (act : ∀ z : V → ℚ, N *ᵥ z =
      M *ᵥ z + (c * z v - K ⬝ᵥ z) • Pi.single u 1 - z v • L) :
    let a := B *ᵥ Pi.single u 1
    let m := B *ᵥ L
    let b := a v
    let t := m v
    let D := (1-K ⬝ᵥ a)*(1-t) + b*(c-K ⬝ᵥ m)
    let Z := (1-t) • a + b • m
    Z v = b ∧ N *ᵥ Z = D • Pi.single u 1 := by
  let e : V → ℚ := Pi.single u 1
  let a := B *ᵥ e
  let m := B *ᵥ L
  let Z := (1 - m v) • a + a v • m
  have hv : Z v = a v := by
    change (1 - m v) * a v + a v * m v = a v
    ring
  refine ⟨hv, ?_⟩
  change N *ᵥ Z = ((1-K ⬝ᵥ a)*(1-m v) + a v*(c-K ⬝ᵥ m)) • e
  have hM : M *ᵥ Z = (1-m v) • e + a v • L := by
    simp only [Z, a, m, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, hMB, Matrix.one_mulVec]
  have hK : K ⬝ᵥ Z = (1-m v)*(K ⬝ᵥ a) + a v*(K ⬝ᵥ m) := by
    simp [Z, dotProduct_add, dotProduct_smul]
  rw [act, hv, hM, hK]
  ext i
  change (1-m v)*e i + a v*L i +
    (c*a v-((1-m v)*(K ⬝ᵥ a)+a v*(K ⬝ᵥ m)))*e i - a v*L i =
    ((1-K ⬝ᵥ a)*(1-m v)+a v*(c-K ⬝ᵥ m))*e i
  ring

end PivotColumnRefit
end Problem
```
