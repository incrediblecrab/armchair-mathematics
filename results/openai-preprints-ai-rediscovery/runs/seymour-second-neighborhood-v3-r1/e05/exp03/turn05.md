```lean
namespace MaxArcInsertion

def dot {V : Type} [Fintype V] (f g : V → ℚ) : ℚ := ∑ i, f i * g i

theorem dot_pos {V : Type} [Fintype V] {b h : V → ℚ}
    (hb : ∀ i, 0 ≤ b i) (hb' : ∃ i, 0 < b i) (hh : ∀ i, 0 < h i) :
    0 < dot b h := by
  obtain ⟨i, hi⟩ := hb'
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hb j) (hh j).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (hh i)⟩

theorem positive_test {V : Type} [Fintype V] (k : V → ℚ) :
    (∃ h : V → ℚ, (∀ i, 0 < h i) ∧ 0 < dot k h) ↔ ∃ j, 0 < k j := by
  classical
  constructor
  · rintro ⟨h, hh, hs⟩
    by_contra! hn
    exact (not_lt_of_ge (Finset.sum_nonpos
      (fun i (_ : i ∈ (Finset.univ : Finset V)) => mul_nonpos_of_nonpos_of_nonneg
        (hn i) (hh i).le))) hs
  · rintro ⟨j, hj⟩
    let m : ℚ := |∑ i, k i| + 1
    have hm : 0 < m := by dsimp [m]; positivity
    let g (i : V) := k j + if i = j then m else 0
    refine ⟨g, fun i => ?_, ?_⟩
    · by_cases hi : i = j <;> simp [g, hi] <;> linarith
    · have he : dot k g = ((∑ i, k i) + m) * k j := by
        simp [dot, g, mul_add, mul_ite, Finset.sum_add_distrib, ← Finset.sum_mul] <;> ring
      rw [he]
      apply mul_pos _ hj
      dsimp [m]
      linarith [neg_le_abs (∑ i, k i)]

theorem normalized_test {V : Type} [Fintype V] (b d : V → ℚ) (a t : ℚ)
    (hb : ∀ i, 0 ≤ b i) (hb' : ∃ i, 0 < b i) :
    (∃ h : V → ℚ, (∀ i, 0 < h i) ∧ dot b h = a ∧ 0 < t + dot d h) ↔
      0 < a ∧ ∃ j, 0 < t * b j + a * d j := by
  classical
  let k (i : V) := t * b i + a * d i
  have expand (h : V → ℚ) : dot k h = t * dot b h + a * dot d h := by
    simp only [dot, k, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have scale (f h : V → ℚ) (s : ℚ) :
      dot f (fun i => s * h i) = s * dot f h := by
    simp only [dot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · rintro ⟨h, hh, he, ht⟩
    have ha := dot_pos hb hb' hh
    rw [he] at ha
    refine ⟨ha, (positive_test k).mp ⟨h, hh, ?_⟩⟩
    rw [expand, he]
    nlinarith [mul_pos ha ht]
  · rintro ⟨ha, hj⟩
    obtain ⟨g, hg, hk⟩ := (positive_test k).mpr hj
    have hbg := dot_pos hb hb' hg
    let s := a / dot b g
    have hs : 0 < s := div_pos ha hbg
    have he : dot b (fun i => s * g i) = a := by
      rw [scale]
      exact div_mul_cancel₀ _ hbg.ne'
    refine ⟨fun i => s * g i, fun i => mul_pos hs (hg i), he, ?_⟩
    have hk' : 0 < dot k (fun i => s * g i) := by
      rw [scale]
      exact mul_pos hs hk
    rw [expand, he] at hk'
    exact (mul_pos_iff_of_pos_left ha).mp (by nlinarith : 0 < a * (t + dot d (fun i => s * g i)))

def Common {V : Type} [Fintype V] (M N : V → V → ℚ) : Prop :=
  ∃ x : V → ℚ, (∀ i, 0 < x i) ∧ (∀ i, 0 < dot (M i) x) ∧ (∀ i, 0 < dot (N i) x)

theorem normalize_common {V : Type} [Fintype V] (M N : V → V → ℚ) (v : V) :
    Common M N ↔ ∃ x : V → ℚ, (∀ i, 0 < x i) ∧ x v = 1 ∧
      (∀ i, 0 < dot (M i) x) ∧ (∀ i, 0 < dot (N i) x) := by
  constructor
  · rintro ⟨w, hw, hm, hn⟩
    have scale (f : V → ℚ) :
        dot f (fun j => w j / w v) = dot f w / w v := by
      simp only [dot, div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
    exact ⟨_, fun j => div_pos (hw j) (hw v), div_self (hw v).ne',
      fun i => (scale (M i)).symm ▸ div_pos (hm i) (hw v),
      fun i => (scale (N i)).symm ▸ div_pos (hn i) (hw v)⟩
  · rintro ⟨x, hx, _, hm, hn⟩
    exact ⟨x, hx, hm, hn⟩

theorem common_insertion_iff {V : Type} [Fintype V] [DecidableEq V]
    (M N B : V → V → ℚ) (u v : V) (L K : Finset V) (c : ℚ)
    (hu : u ∉ L) (hb : ∀ i j, 0 ≤ B i j)
    (leftInv : ∀ x i, dot (B i) (fun j => dot (M j) x) = x i)
    (rightInv : ∀ x i, dot (M i) (fun j => dot (B j) x) = x i)
    (update : ∀ x i, dot (N i) x = dot (M i) x +
      (if i = u then c * x v - ∑ j ∈ K, x j else 0) -
      (if i ∈ L then x v else 0)) :
    let a := 1 - ∑ l ∈ L, B v l
    let t := c - ∑ k ∈ K, ∑ l ∈ L, B k l
    Common M N ↔ 0 < a ∧ ∃ j, 0 < t * B v j +
      a * ((if j = u then 1 else 0) - ∑ k ∈ K, B k j) := by
  classical
  let p (i : V) := ∑ l ∈ L, B i l
  let d (j : V) : ℚ := (if j = u then 1 else 0) - ∑ k ∈ K, B k j
  let shift (h : V → ℚ) (j : V) : ℚ := (if j ∈ L then 1 else 0) + h j
  have nz (i : V) : ∃ j, 0 < B i j := by
    by_contra! hn
    have hz (j : V) := le_antisymm (hn j) (hb i j)
    have he := leftInv (fun _ => 1) i
    simp [dot, hz] at he
  have hf : Finset.univ.filter (fun j => j ∈ L) = L := by ext j; simp
  have sh (h : V → ℚ) (i : V) : dot (B i) (shift h) = p i + dot (B i) h := by
    simp only [dot, shift, p, mul_add, mul_ite, mul_one, mul_zero,
      Finset.sum_add_distrib, ← Finset.sum_filter, hf]
  have dh (h : V → ℚ) : dot d h = h u - ∑ i ∈ K, dot (B i) h := by
    have ht : (∑ i ∈ K, dot (B i) h) = dot (fun j => ∑ i ∈ K, B i j) h := by
      unfold dot
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    rw [ht]
    simp [dot, d, sub_mul, Finset.sum_sub_distrib, ite_mul]
  have tail (h : V → ℚ) : c + h u - ∑ i ∈ K, dot (B i) (shift h) =
      (c - ∑ i ∈ K, p i) + dot d h := by
    simp_rw [sh]
    rw [Finset.sum_add_distrib, dh]
    ring
  change Common M N ↔ 0 < 1 - p v ∧ ∃ j, 0 < _ * B v j + (1 - p v) * d j
  rw [← normalized_test (B v) d (1 - p v) (c - ∑ i ∈ K, p i) (hb v) (nz v),
    normalize_common M N v]
  constructor
  · rintro ⟨x, _, xv, hm, hn⟩
    let h (i : V) := dot (M i) x - if i ∈ L then 1 else 0
    have hh (i : V) : 0 < h i := by
      by_cases hi : i ∈ L
      · have ne : i ≠ u := fun e => hu (e ▸ hi)
        simpa [h, update, ne, hi, xv] using hn i
      · simpa [h, hi] using hm i
    have eh : shift h = fun i => dot (M i) x := by funext i; simp [shift, h]
    have xb (i : V) : dot (B i) (shift h) = x i := by rw [eh]; exact leftInv x i
    have ev := sh h v
    rw [xb, xv] at ev
    have et := tail h
    simp_rw [xb] at et
    have gu : h u = dot (M u) x := by simp [h, hu]
    rw [gu] at et
    have hp := hn u
    rw [update] at hp
    simp [xv, hu] at hp
    exact ⟨h, hh, by linarith, by linarith⟩
  · rintro ⟨h, hh, ev, et⟩
    let x (i : V) := dot (B i) (shift h)
    have sp (i : V) : 0 < shift h i := by
      by_cases hi : i ∈ L <;> simp [shift, hi] <;> linarith [hh i]
    have mx (i : V) : dot (M i) x = shift h i := rightInv _ i
    have xv : x v = 1 := by dsimp only [x]; rw [sh, ev]; ring
    refine ⟨x, fun i => dot_pos (hb i) (nz i) sp, xv, fun i => (mx i).symm ▸ sp i, ?_⟩
    intro i
    rw [update, mx, xv]
    by_cases ei : i = u
    · subst i
      have e := tail h
      change c + h u - ∑ j ∈ K, x j = _ at e
      simp [shift, hu]
      linarith
    · by_cases hi : i ∈ L <;> simp [shift, ei, hi] <;> linarith [hh i]

theorem emptyL_cut {V : Type} [Fintype V] [DecidableEq V]
    (M N B : V → V → ℚ) (u v : V) (K : Finset V) (c : ℚ)
    (hb : ∀ i j, 0 ≤ B i j)
    (leftInv : ∀ x i, dot (B i) (fun j => dot (M j) x) = x i)
    (rightInv : ∀ x i, dot (M i) (fun j => dot (B j) x) = x i)
    (update : ∀ x i, dot (N i) x = dot (M i) x +
      (if i = u then c * x v - ∑ j ∈ K, x j else 0))
    (forbid : ¬ Common M N) (j : V) :
    c * B v j + (if j = u then 1 else 0) ≤ ∑ k ∈ K, B k j := by
  by_contra! hs
  apply forbid
  apply (common_insertion_iff M N B u v ∅ K c (by simp) hb leftInv rightInv
    (by simpa using update)).mpr
  have pos : 0 < c * B v j + ((if j = u then 1 else 0) - ∑ k ∈ K, B k j) := by
    linarith
  simpa using (show (0 : ℚ) < 1 ∧ ∃ z, 0 < c * B v z +
    ((if z = u then 1 else 0) - ∑ k ∈ K, B k z) from ⟨by norm_num, j, pos⟩)

end MaxArcInsertion
```
