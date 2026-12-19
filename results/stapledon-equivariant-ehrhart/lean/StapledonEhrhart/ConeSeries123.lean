import StapledonEhrhart.Defs123

/-!
# Conjecture 12.3, proof step: the series of the cone

The height series of the lattice points of the cone times (1 − t^r)^e is the polynomial
Σ_S (box polynomial of S) · (1 − t^r)^(e − |S|), whose value at 1 is the number of box points of the
cells with |S| = e (`coneSeries_mul`).
-/

namespace Stapledon123

open Finset Matrix Polynomial
open scoped Pointwise
open Stapledon122 (toReal polytope fixedLatticePoints ehrhartSeries phiSeries IsSetup)

section Mod_B2_Series
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace B2

theorem toReal_add (x y : ι → ℤ) : toReal (x + y) = toReal x + toReal y := by
  funext k; simp [toReal]

theorem toReal_sub (x y : ι → ℤ) : toReal (x - y) = toReal x - toReal y := by
  funext k; simp [toReal]

/-- The real height of a combination of generators of height `r`. -/
theorem height_real {N : ℕ} (w : Fin N → (ι → ℤ)) (ℓ : ι → ℤ) (r : ℕ)
    (hw : ∀ i, ℓ ⬝ᵥ w i = (r : ℤ)) (x : ι → ℤ) (c : Fin N → ℝ)
    (hx : toReal x = ∑ i, c i • toReal (w i)) :
    ((ℓ ⬝ᵥ x : ℤ) : ℝ) = (r : ℝ) * ∑ i, c i := by
  have h1 : ∀ y : ι → ℤ, ((ℓ ⬝ᵥ y : ℤ) : ℝ) = ∑ k, (ℓ k : ℝ) * toReal y k := by
    intro y; simp [dotProduct, toReal]
  rw [h1, hx, Finset.mul_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := h1 (w i)
  rw [hw i] at h2
  calc ∑ k, (ℓ k : ℝ) * (c i * toReal (w i) k)
      = c i * ∑ k, (ℓ k : ℝ) * toReal (w i) k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = (r : ℝ) * c i := by rw [← h2]; push_cast; ring

theorem height_nonneg {N : ℕ} (w : Fin N → (ι → ℤ)) (ℓ : ι → ℤ) (r : ℕ)
    (hw : ∀ i, ℓ ⬝ᵥ w i = (r : ℤ)) (x : ι → ℤ) (c : Fin N → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hx : toReal x = ∑ i, c i • toReal (w i)) : 0 ≤ ℓ ⬝ᵥ x := by
  have h := height_real w ℓ r hw x c hx
  have : (0 : ℝ) ≤ (r : ℝ) * ∑ i, c i :=
    mul_nonneg (Nat.cast_nonneg r) (Finset.sum_nonneg fun i _ => hc i)
  rw [← h] at this
  exact_mod_cast this

theorem coef_le {N : ℕ} (w : Fin N → (ι → ℤ)) (ℓ : ι → ℤ) (r : ℕ) (hr : 0 < r)
    (hw : ∀ i, ℓ ⬝ᵥ w i = (r : ℤ)) (x : ι → ℤ) (c : Fin N → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hx : toReal x = ∑ i, c i • toReal (w i)) (m : ℕ) (hm : ℓ ⬝ᵥ x = (m : ℤ)) (j : Fin N) :
    c j ≤ m := by
  have h := height_real w ℓ r hw x c hx
  rw [hm] at h
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hs : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => hc i
  have hj : c j ≤ ∑ i, c i := Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ j)
  have : ∑ i, c i ≤ (r : ℝ) * ∑ i, c i := by nlinarith
  push_cast at h
  linarith

theorem finite_of_bound {N : ℕ} (w : Fin N → (ι → ℤ)) (b : ℕ) (A : Set (ι → ℤ))
    (hA : ∀ x ∈ A, ∃ c : Fin N → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ b) ∧
      toReal x = ∑ i, c i • toReal (w i)) : A.Finite := by
  refine (Set.finite_Icc (-(fun k => (b : ℤ) * ∑ i, |w i k|))
    (fun k => (b : ℤ) * ∑ i, |w i k|)).subset ?_
  intro x hx
  obtain ⟨c, hc, hx⟩ := hA x hx
  have key : ∀ k, |(x k : ℝ)| ≤ (b : ℝ) * ∑ i, |(w i k : ℝ)| := by
    intro k
    have hk : (x k : ℝ) = ∑ i, c i * (w i k : ℝ) := by
      have := congrFun hx k
      simpa [toReal, Finset.sum_apply] using this
    rw [hk, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hc i).1]
    exact mul_le_mul_of_nonneg_right (hc i).2 (abs_nonneg _)
  have key' : ∀ k, |x k| ≤ (b : ℤ) * ∑ i, |w i k| := by
    intro k
    have := key k
    exact_mod_cast this
  refine ⟨fun k => ?_, fun k => ?_⟩
  · simp only [Pi.neg_apply]; exact neg_le_of_abs_le (key' k)
  · exact le_of_abs_le (key' k)

/-- Coefficients on an independent `S` are unique. -/
theorem coef_unique {N : ℕ} {w : Fin N → (ι → ℤ)} {S : Finset (Fin N)} (hS : IndepOn w S)
    {c c' : Fin N → ℝ} (hc : ∀ i ∉ S, c i = 0) (hc' : ∀ i ∉ S, c' i = 0)
    (h : ∑ i, c i • toReal (w i) = ∑ i, c' i • toReal (w i)) : c = c' := by
  have hsum : ∑ i : S, (c i - c' i) • toReal (w i) = 0 := by
    rw [Finset.sum_coe_sort S (fun i => (c i - c' i) • toReal (w i))]
    rw [Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hc i hi, hc' i hi])]
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  have hS' : LinearIndependent ℝ (fun i : S => toReal (w i)) := hS
  have := Fintype.linearIndependent_iff.mp hS' (fun i => c i - c' i) hsum
  funext i
  by_cases hi : i ∈ S
  · exact sub_eq_zero.mp (this ⟨i, hi⟩)
  · rw [hc i hi, hc' i hi]

theorem sum_shift {N : ℕ} (v : Fin N → (ι → ℝ)) (c : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    ∑ j, (c j + if j = i then t else 0) • v j = ∑ j, c j • v j + t • v i := by
  simp [add_smul, Finset.sum_add_distrib, ite_smul]

/-- Lattice points with coefficients positive on `S`, zero off `S`, at most `1` on `J`. -/
def Lset {N : ℕ} (w : Fin N → (ι → ℤ)) (S J : Finset (Fin N)) : Set (ι → ℤ) :=
  {x | ∃ c : Fin N → ℝ, (∀ i ∈ S, 0 < c i) ∧ (∀ i ∉ S, c i = 0) ∧ (∀ i ∈ J, c i ≤ 1) ∧
    toReal x = ∑ i, c i • toReal (w i)}

/-- The slice of a set at integer height `n`. -/
def sl (ℓ : ι → ℤ) (A : Set (ι → ℤ)) (n : ℤ) : Set (ι → ℤ) := {x | x ∈ A ∧ ℓ ⬝ᵥ x = n}

/-- The height generating series of a set. -/
noncomputable def hs (ℓ : ι → ℤ) (A : Set (ι → ℤ)) : PowerSeries ℤ :=
  PowerSeries.mk fun m => ((sl ℓ A (m : ℤ)).ncard : ℤ)

theorem Lset_nonneg {N : ℕ} {w : Fin N → (ι → ℤ)} {S J : Finset (Fin N)} {x : ι → ℤ}
    (hx : x ∈ Lset w S J) : ∃ c : Fin N → ℝ, (∀ i, 0 ≤ c i) ∧ toReal x = ∑ i, c i • toReal (w i) := by
  obtain ⟨c, h1, h2, -, h4⟩ := hx
  refine ⟨c, fun i => ?_, h4⟩
  by_cases hi : i ∈ S
  · exact (h1 i hi).le
  · exact (h2 i hi).ge

theorem slice_finite {N : ℕ} (w : Fin N → (ι → ℤ)) (ℓ : ι → ℤ) (r : ℕ) (hr : 0 < r)
    (hw : ∀ i, ℓ ⬝ᵥ w i = (r : ℤ)) (A : Set (ι → ℤ))
    (hA : ∀ x ∈ A, ∃ c : Fin N → ℝ, (∀ i, 0 ≤ c i) ∧ toReal x = ∑ i, c i • toReal (w i))
    (m : ℕ) : (sl ℓ A (m : ℤ)).Finite := by
  refine finite_of_bound w m _ fun x hx => ?_
  obtain ⟨c, hc, hxc⟩ := hA x hx.1
  exact ⟨c, fun i => ⟨hc i, coef_le w ℓ r hr hw x c hc hxc m hx.2 i⟩, hxc⟩

/-- The shift `x ↦ x + w i` maps the slice at `m - r` onto the points with `c i > 1`. -/
theorem diff_eq {N : ℕ} (w : Fin N → (ι → ℤ)) (ℓ : ι → ℤ) (r : ℕ)
    (hw : ∀ i, ℓ ⬝ᵥ w i = (r : ℤ)) {S J : Finset (Fin N)} (hS : IndepOn w S) {i : Fin N}
    (hi : i ∈ S) (hiJ : i ∉ J) (m : ℤ) :
    sl ℓ (Lset w S J) m \ sl ℓ (Lset w S (insert i J)) m =
      (fun x => x + w i) '' sl ℓ (Lset w S J) (m - r) := by
  ext y
  simp only [Set.mem_sdiff, Set.mem_image, sl, Lset, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨⟨c, h1, h2, h3, h4⟩, hy⟩, hn⟩
    have hci : 1 < c i := by
      by_contra hle
      push_neg at hle
      refine hn ⟨⟨c, h1, h2, fun j hj => ?_, h4⟩, hy⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hle
      · exact h3 j hj
    refine ⟨y - w i, ⟨⟨fun j => c j + if j = i then -1 else 0, fun j hj => ?_, fun j hj => ?_,
      fun j hj => ?_, ?_⟩, ?_⟩, by simp⟩
    · show 0 < c j + (if j = i then (-1 : ℝ) else 0)
      by_cases hji : j = i
      · rw [if_pos hji, hji]; linarith
      · rw [if_neg hji, add_zero]; exact h1 j hj
    · show c j + (if j = i then (-1 : ℝ) else 0) = 0
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      rw [if_neg hji, add_zero]; exact h2 j hj
    · show c j + (if j = i then (-1 : ℝ) else 0) ≤ 1
      have hji : j ≠ i := fun h => hiJ (h ▸ hj)
      rw [if_neg hji, add_zero]; exact h3 j hj
    · rw [toReal_sub, h4, sum_shift]; simp [sub_eq_add_neg]
    · rw [dotProduct_sub, hy, hw i]
  · rintro ⟨x, ⟨⟨c, h1, h2, h3, h4⟩, hx⟩, rfl⟩
    have hc' : toReal (x + w i) = ∑ j, (c j + if j = i then 1 else 0) • toReal (w j) := by
      rw [toReal_add, h4, sum_shift, one_smul]
    refine ⟨⟨⟨fun j => c j + if j = i then 1 else 0, fun j hj => ?_, fun j hj => ?_,
      fun j hj => ?_, hc'⟩, ?_⟩, ?_⟩
    · show 0 < c j + (if j = i then (1 : ℝ) else 0)
      by_cases hji : j = i
      · rw [if_pos hji]; linarith [h1 j hj]
      · rw [if_neg hji, add_zero]; exact h1 j hj
    · show c j + (if j = i then (1 : ℝ) else 0) = 0
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      rw [if_neg hji, add_zero]; exact h2 j hj
    · show c j + (if j = i then (1 : ℝ) else 0) ≤ 1
      have hji : j ≠ i := fun h => hiJ (h ▸ hj)
      rw [if_neg hji, add_zero]; exact h3 j hj
    · rw [dotProduct_add, hx, hw i]; ring
    · rintro ⟨⟨d, -, d2, d3, d4⟩, -⟩
      have hcd : d = fun j => c j + if j = i then 1 else 0 := by
        refine coef_unique hS d2 (fun j hj => ?_) (d4.symm.trans hc')
        have hji : j ≠ i := fun h => hj (h ▸ hi)
        simp [hji, h2 j hj]
      have h5 := d3 i (Finset.mem_insert_self i J)
      rw [hcd] at h5
      have h6 : c i + (if i = i then (1 : ℝ) else 0) ≤ 1 := h5
      rw [if_pos rfl] at h6
      linarith [h1 i hi]

theorem rec_step {N : ℕ} (w : Fin N → (ι → ℤ)) (ℓ : ι → ℤ) (r : ℕ) (hr : 0 < r)
    (hw : ∀ i, ℓ ⬝ᵥ w i = (r : ℤ)) {S J : Finset (Fin N)} (hS : IndepOn w S) {i : Fin N}
    (hi : i ∈ S) (hiJ : i ∉ J) (m : ℕ) :
    ((sl ℓ (Lset w S J) (m : ℤ)).ncard : ℤ) =
      (sl ℓ (Lset w S (insert i J)) (m : ℤ)).ncard +
        (if r ≤ m then ((sl ℓ (Lset w S J) ((m - r : ℕ) : ℤ)).ncard : ℤ) else 0) := by
  have hsub : sl ℓ (Lset w S (insert i J)) (m : ℤ) ⊆ sl ℓ (Lset w S J) (m : ℤ) := by
    rintro x ⟨⟨c, h1, h2, h3, h4⟩, hx⟩
    exact ⟨⟨c, h1, h2, fun j hj => h3 j (Finset.mem_insert_of_mem hj), h4⟩, hx⟩
  have hfin := slice_finite w ℓ r hr hw (Lset w S J) (fun x hx => Lset_nonneg hx) m
  have h := Set.ncard_sdiff_add_ncard_of_subset hsub hfin
  rw [diff_eq w ℓ r hw hS hi hiJ, Set.ncard_image_of_injective _ (add_left_injective (w i))] at h
  rw [← h]
  push_cast
  split_ifs with hrm
  · rw [Nat.cast_sub hrm]; ring
  · have : sl ℓ (Lset w S J) ((m : ℤ) - r) = ∅ := by
      ext x
      simp only [sl, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx hxm
      obtain ⟨c, hc, hxc⟩ := Lset_nonneg hx
      have := height_nonneg w ℓ r hw x c hc hxc
      omega
    rw [this, Set.ncard_empty]; ring

theorem mk_mul_one_sub (a : ℕ → ℤ) (r : ℕ) :
    PowerSeries.mk a * (((1 - X ^ r : ℤ[X])) : PowerSeries ℤ) =
      PowerSeries.mk (fun m => a m - if r ≤ m then a (m - r) else 0) := by
  ext m
  rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X, mul_sub,
    mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  simp only [PowerSeries.coeff_mk]

theorem hs_step {N : ℕ} (w : Fin N → (ι → ℤ)) (ℓ : ι → ℤ) (r : ℕ) (hr : 0 < r)
    (hw : ∀ i, ℓ ⬝ᵥ w i = (r : ℤ)) {S J : Finset (Fin N)} (hS : IndepOn w S) {i : Fin N}
    (hi : i ∈ S) (hiJ : i ∉ J) :
    hs ℓ (Lset w S J) * (((1 - X ^ r : ℤ[X])) : PowerSeries ℤ) = hs ℓ (Lset w S (insert i J)) := by
  rw [hs, mk_mul_one_sub, hs]
  congr 1
  funext m
  rw [rec_step w ℓ r hr hw hS hi hiJ m]
  ring

theorem hs_mul_pow {N : ℕ} (w : Fin N → (ι → ℤ)) (ℓ : ι → ℤ) (r : ℕ) (hr : 0 < r)
    (hw : ∀ i, ℓ ⬝ᵥ w i = (r : ℤ)) {S : Finset (Fin N)} (hS : IndepOn w S) (J : Finset (Fin N))
    (hJ : J ⊆ S) :
    hs ℓ (Lset w S ∅) * (((1 - X ^ r : ℤ[X])) : PowerSeries ℤ) ^ J.card = hs ℓ (Lset w S J) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hiJ ih =>
    have hJ' : J ⊆ S := (Finset.subset_insert i J).trans hJ
    rw [Finset.card_insert_of_notMem hiJ, pow_succ, ← mul_assoc, ih hJ',
      hs_step w ℓ r hr hw hS (hJ (Finset.mem_insert_self i J)) hiJ]

theorem Lset_self {N : ℕ} (w : Fin N → (ι → ℤ)) (S : Finset (Fin N)) :
    Lset w S S = boxSet w S := by
  ext x
  constructor
  · rintro ⟨c, h1, h2, h3, h4⟩
    exact ⟨c, fun i hi => ⟨h1 i hi, h3 i hi⟩, h2, h4⟩
  · rintro ⟨c, h1, h2, h4⟩
    exact ⟨c, fun i hi => (h1 i hi).1, h2, fun i hi => (h1 i hi).2, h4⟩

theorem mem_Lset_empty {N : ℕ} (w : Fin N → (ι → ℤ)) (S : Finset (Fin N)) (x : ι → ℤ) :
    x ∈ Lset w S ∅ ↔ toReal x ∈ openCone w S := by
  constructor
  · rintro ⟨c, h1, h2, -, h4⟩; exact ⟨c, h1, h2, h4⟩
  · rintro ⟨c, h1, h2, h4⟩; exact ⟨c, h1, h2, by simp, h4⟩

theorem box_series {N : ℕ} (w : Fin N → (ι → ℤ)) (ℓ : ι → ℤ) (r : ℕ)
    (hw : ∀ i, ℓ ⬝ᵥ w i = (r : ℤ)) (S : Finset (Fin N)) :
    ∃ B : ℤ[X], hs ℓ (boxSet w S) = (B : PowerSeries ℤ) ∧
      B.eval 1 = ((boxSet w S).ncard : ℤ) := by
  classical
  have hnn : ∀ x ∈ boxSet w S, ∃ c : Fin N → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ (1 : ℕ)) ∧
      toReal x = ∑ i, c i • toReal (w i) := by
    rintro x ⟨c, h1, h2, h4⟩
    refine ⟨c, fun i => ?_, h4⟩
    by_cases hi : i ∈ S
    · exact ⟨(h1 i hi).1.le, by simpa using (h1 i hi).2⟩
    · rw [h2 i hi]; simp
  have hfin : (boxSet w S).Finite := finite_of_bound w 1 _ hnn
  refine ⟨∑ x ∈ hfin.toFinset, X ^ (ℓ ⬝ᵥ x).toNat, ?_, ?_⟩
  · ext m
    rw [hs, PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    rw [Finset.sum_boole]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [sl, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_coe, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hx, hxm⟩; exact ⟨hx, by rw [hxm]; simp⟩
    · rintro ⟨hx, hxm⟩
      obtain ⟨c, hc, hxc⟩ := hnn x hx
      have := height_nonneg w ℓ r hw x c (fun i => (hc i).1) hxc
      exact ⟨hx, by rw [hxm, Int.toNat_of_nonneg this]⟩
  · rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    rw [Set.ncard_eq_toFinset_card _ hfin]

/-- The cone slice splits over the open cones of the partition. -/
theorem slice_partition {N : ℕ} (w : Fin N → (ι → ℤ)) (ℓ : ι → ℤ) (r : ℕ) (hr : 0 < r)
    (hw : ∀ i, ℓ ⬝ᵥ w i = (r : ℤ)) (G : Finset (Finset (Fin N)))
    (hpart : ∀ y ∈ cone w, ∃! S, S ∈ G ∧ y ∈ openCone w S) (m : ℕ) :
    (coneSlice w ℓ m).ncard = ∑ S ∈ G, (sl ℓ (Lset w S ∅) (m : ℤ)).ncard := by
  classical
  have hfin : (coneSlice w ℓ m).Finite := by
    refine finite_of_bound w m _ fun x hx => ?_
    obtain ⟨c, hc, hxc⟩ := hx.1
    exact ⟨c, fun i => ⟨hc i, coef_le w ℓ r hr hw x c hc hxc m hx.2 i⟩, hxc⟩
  have hcone : ∀ S x, x ∈ Lset w S ∅ → toReal x ∈ cone w := by
    intro S x hx
    obtain ⟨c, hc, hxc⟩ := Lset_nonneg hx
    exact ⟨c, hc, hxc⟩
  have hU : hfin.toFinset = G.biUnion (fun S => hfin.toFinset.filter (fun x => x ∈ Lset w S ∅)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hx
      have hx' : x ∈ coneSlice w ℓ m := (Set.Finite.mem_toFinset hfin).mp hx
      obtain ⟨S, ⟨hSG, hS⟩, -⟩ := hpart (toReal x) hx'.1
      exact ⟨S, hSG, hx, (mem_Lset_empty w S x).mpr hS⟩
    · rintro ⟨S, -, hx, -⟩; exact hx
  rw [Set.ncard_eq_toFinset_card _ hfin, hU, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [Finset.coe_filter, sl, Set.mem_setOf_eq, Finset.mem_coe, Set.Finite.mem_toFinset,
      coneSlice]
    constructor
    · rintro ⟨⟨-, hm⟩, hx⟩; exact ⟨hx, hm⟩
    · rintro ⟨hx, hm⟩; exact ⟨⟨hcone S x hx, hm⟩, hx⟩
  · intro S hS S' hS' hne
    refine Finset.disjoint_left.mpr fun x hx hx' => hne ?_
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hx').2
    exact (hpart (toReal x) (hcone S x h1)).unique ⟨hS, (mem_Lset_empty w S x).mp h1⟩
      ⟨hS', (mem_Lset_empty w S' x).mp h2⟩

end B2

/-! Module B2 (cone series). -/
theorem coneSeries_mul {N : ℕ} (w : Fin N → (ι → ℤ)) (ℓ : ι → ℤ) (r : ℕ) (hr : 0 < r)
    (hw : ∀ i, ℓ ⬝ᵥ w i = (r : ℤ)) (G : Finset (Finset (Fin N))) (hG : ∀ S ∈ G, IndepOn w S)
    (hpart : ∀ y ∈ cone w, ∃! S, S ∈ G ∧ y ∈ openCone w S) (e : ℕ) (he : ∀ S ∈ G, S.card ≤ e) :
    ∃ R : ℤ[X],
      PowerSeries.mk (fun m => ((coneSlice w ℓ m).ncard : ℤ)) *
          (((1 - X ^ r) ^ e : ℤ[X]) : PowerSeries ℤ) = (R : PowerSeries ℤ) ∧
        R.eval 1 = ∑ S ∈ G.filter (fun S => S.card = e), ((boxSet w S).ncard : ℤ) := by
  classical
  choose B hB1 hB2 using fun S => B2.box_series w ℓ r hw S
  have hser : PowerSeries.mk (fun m => ((coneSlice w ℓ m).ncard : ℤ)) =
      ∑ S ∈ G, B2.hs ℓ (B2.Lset w S ∅) := by
    ext m
    rw [PowerSeries.coeff_mk, map_sum, B2.slice_partition w ℓ r hr hw G hpart m]
    push_cast
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [B2.hs, PowerSeries.coeff_mk]
  have hcoe : ∀ p : ℤ[X], (p : PowerSeries ℤ) = Polynomial.coeToPowerSeries.ringHom p :=
    fun _ => Polynomial.coeToPowerSeries.ringHom_apply.symm
  refine ⟨∑ S ∈ G, B S * (1 - X ^ r) ^ (e - S.card), ?_, ?_⟩
  · rw [hser, Finset.sum_mul, hcoe (∑ S ∈ G, B S * (1 - X ^ r) ^ (e - S.card)), map_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [map_mul, map_pow, ← hcoe, ← hcoe, Polynomial.coe_pow]
    conv_lhs => rw [← Nat.add_sub_of_le (he S hS), pow_add, ← mul_assoc,
      B2.hs_mul_pow w ℓ r hr hw (hG S hS) S (Finset.Subset.refl S), B2.Lset_self, hB1]
  · rw [Polynomial.eval_finsetSum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_pow, hB2]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, sub_self]
    by_cases h : S.card = e
    · simp [h]
    · rw [if_neg h, zero_pow (by have := he S hS; omega), mul_zero]
end Mod_B2_Series

end Stapledon123
