import StapledonEhrhart.Defs123

/-!
# Conjecture 12.3, proof step: box counts

An independent set S has |S| ≤ rank F (`card_le_finrank`), and for |S| = rank F the half-open box
of S has [F : Λ_S] lattice points (`boxSet_ncard`).
-/

namespace Stapledon123

open Finset Matrix Polynomial
open scoped Pointwise
open Stapledon122 (toReal polytope fixedLatticePoints ehrhartSeries phiSeries IsSetup)

section Mod_C_Box
namespace C

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem toReal_injective : Function.Injective (toReal : (ι → ℤ) → (ι → ℝ)) := by
  intro a b h
  funext k
  have := congrFun h k
  simp only [toReal] at this
  exact_mod_cast this

omit [Fintype ι] [DecidableEq ι] in
theorem toReal_sub (a b : ι → ℤ) : toReal (a - b) = toReal a - toReal b := by
  funext k; simp [toReal]

omit [Fintype ι] [DecidableEq ι] in
theorem toReal_sum_smul {α : Type} (s : Finset α) (n : α → ℤ) (u : α → ι → ℤ) :
    toReal (∑ a ∈ s, n a • u a) = ∑ a ∈ s, (n a : ℝ) • toReal (u a) := by
  funext k; simp [toReal, Finset.sum_apply]

omit [DecidableEq ι] in
/-- ℝ-independent lattice vectors in `L` number at most the rank of `L`. -/
theorem card_le_of_indep {α : Type} [Fintype α] (u : α → ι → ℤ)
    (hu : LinearIndependent ℝ (fun a => toReal (u a)))
    (L : Submodule ℤ (ι → ℤ)) (huL : ∀ a, u a ∈ L) : Fintype.card α ≤ Module.finrank ℤ L := by
  have hind : LinearIndependent ℤ (fun a => (⟨u a, huL a⟩ : L)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have h1 : ∑ b, g b • u b = 0 := by
      have := congrArg Subtype.val hg
      simpa [Submodule.coe_sum] using this
    have h2 : ∑ b, (g b : ℝ) • toReal (u b) = 0 := by
      have := congrArg toReal h1
      rw [toReal_sum_smul] at this
      rw [this]; funext k; simp [toReal]
    have := (Fintype.linearIndependent_iff.mp hu) (fun b => (g b : ℝ)) h2 a
    simpa using this
  exact hind.fintype_card_le_finrank

omit [Fintype ι] [DecidableEq ι] in
theorem sum_restrict {N : ℕ} (w : Fin N → (ι → ℤ)) (S : Finset (Fin N)) (c : Fin N → ℝ)
    (hc : ∀ i ∉ S, c i = 0) :
    ∑ i, c i • toReal (w i) = ∑ i : S, c i • toReal (w i) := by
  have h : ∑ i ∈ S, c i • toReal (w i) = ∑ i, c i • toReal (w i) :=
    Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by rw [hc i hi, zero_smul])
  rw [← h]
  exact (Finset.sum_coe_sort S (fun i => c i • toReal (w i))).symm

omit [Fintype ι] [DecidableEq ι] in
theorem coeff_unique {α : Type} [Fintype α] {v : α → (ι → ℝ)} (hv : LinearIndependent ℝ v)
    (a b : α → ℝ) (h : ∑ i, a i • v i = ∑ i, b i • v i) : a = b := by
  funext i
  have := Fintype.linearIndependent_iff.mp hv (fun j => a j - b j) (by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]) i
  exact sub_eq_zero.mp this

omit [DecidableEq ι] in
/-- Every point of `L` lies in the real span of the `w i`, `i ∈ S`, when `|S| = rank L`. -/
theorem mem_span_of_mem {N : ℕ} (w : Fin N → (ι → ℤ)) (S : Finset (Fin N)) (hS : IndepOn w S)
    (L : Submodule ℤ (ι → ℤ)) (hwL : ∀ i ∈ S, w i ∈ L) (hcard : S.card = Module.finrank ℤ L)
    (y : ι → ℤ) (hy : y ∈ L) :
    toReal y ∈ Submodule.span ℝ (Set.range (fun i : S => toReal (w i))) := by
  by_contra hn
  have hS' : LinearIndependent ℝ (fun i : S => toReal (w i)) := hS
  have hind := LinearIndependent.option hS' hn
  have := card_le_of_indep (fun o : Option S => Option.casesOn' o y (fun i : S => w i)) ?_ L ?_
  · simp only [Fintype.card_option, Fintype.card_coe] at this
    omega
  · convert hind using 1
    funext o
    cases o <;> rfl
  · intro o
    cases o with
    | none => exact hy
    | some i => exact hwL i i.2

end C

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem card_le_finrank {N : ℕ} (w : Fin N → (ι → ℤ)) (S : Finset (Fin N)) (hS : IndepOn w S)
    (L : Submodule ℤ (ι → ℤ)) (hwL : ∀ i ∈ S, w i ∈ L) : S.card ≤ Module.finrank ℤ L := by
  have := C.card_le_of_indep (fun i : S => w i) hS L (fun i => hwL i i.2)
  simpa using this

theorem boxSet_ncard {N : ℕ} (w : Fin N → (ι → ℤ)) (S : Finset (Fin N)) (hS : IndepOn w S)
    (L : Submodule ℤ (ι → ℤ)) (hwL : ∀ i ∈ S, w i ∈ L) (hcard : S.card = Module.finrank ℤ L)
    (hsat : ∀ x : ι → ℤ,
      toReal x ∈ Submodule.span ℝ (Set.range (fun i : S => toReal (w i))) → x ∈ L) :
    (boxSet w S).ncard =
      (Submodule.span ℤ (w '' (S : Set (Fin N)))).toAddSubgroup.relIndex L.toAddSubgroup := by
  classical
  have hS' : LinearIndependent ℝ (fun i : S => toReal (w i)) := hS
  have hboxL : ∀ x ∈ boxSet w S, x ∈ L := by
    rintro x ⟨c, -, hc0, hx⟩
    apply hsat
    rw [hx, C.sum_restrict w S c hc0]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  show (boxSet w S).ncard = Nat.card (L.toAddSubgroup ⧸
    (Submodule.span ℤ (w '' (S : Set (Fin N)))).toAddSubgroup.addSubgroupOf L.toAddSubgroup)
  rw [← Nat.card_coe_set_eq]
  let φ : boxSet w S → (L.toAddSubgroup ⧸
      (Submodule.span ℤ (w '' (S : Set (Fin N)))).toAddSubgroup.addSubgroupOf L.toAddSubgroup) :=
    fun x => QuotientAddGroup.mk ⟨x.1, hboxL x.1 x.2⟩
  apply Nat.card_eq_of_bijective φ
  constructor
  · rintro ⟨x, hx⟩ ⟨x', hx'⟩ hxx
    apply Subtype.ext
    show x = x'
    simp only [φ, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
      AddSubgroup.coe_neg, Submodule.mem_toAddSubgroup] at hxx
    obtain ⟨n, hn⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℤ).mp hxx
    obtain ⟨c, hc1, hc0, hcx⟩ := hx
    obtain ⟨c', hc1', hc0', hcx'⟩ := hx'
    have key : (fun i : S => c' i - c i) = (fun i : S => (n i : ℝ)) := by
      apply C.coeff_unique hS'
      calc ∑ i : S, (c' i - c i) • toReal (w i)
          = ∑ i : S, c' i • toReal (w i) - ∑ i : S, c i • toReal (w i) := by
            simp only [sub_smul, Finset.sum_sub_distrib]
        _ = toReal x' - toReal x := by
            rw [hcx, hcx', C.sum_restrict w S c hc0, C.sum_restrict w S c' hc0']
        _ = toReal (∑ i : S, n i • w i) := by
            rw [hn]; funext k; simp [toReal]; ring
        _ = ∑ i : S, (n i : ℝ) • toReal (w i) := C.toReal_sum_smul _ _ _
    have hcc : ∀ i : S, c' i = c i := by
      intro i
      have hk := congrFun key i
      have a1 := hc1 i i.2
      have a2 := hc1' i i.2
      have h1 : (n i : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < n i := by linarith
      have h3 : n i = 0 := by
        have : n i < 1 := by exact_mod_cast h1
        have : -1 < n i := by exact_mod_cast h2
        omega
      rw [h3, Int.cast_zero] at hk
      linarith
    apply C.toReal_injective
    rw [hcx, hcx', C.sum_restrict w S c hc0, C.sum_restrict w S c' hc0']
    exact Finset.sum_congr rfl (fun i _ => by rw [hcc i])
  · intro q
    obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hyL : y ∈ L := hy
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (C.mem_span_of_mem w S hS L hwL hcard y hyL)
    let k : S → ℤ := fun i => ⌈d i⌉ - 1
    let x : ι → ℤ := y - ∑ i : S, k i • w i
    let c : Fin N → ℝ := fun j => if h : j ∈ S then d ⟨j, h⟩ - k ⟨j, h⟩ else 0
    have hc0 : ∀ j ∉ S, c j = 0 := fun j hj => by simp [c, hj]
    have hcS : ∀ j (hj : j ∈ S), c j = d ⟨j, hj⟩ - k ⟨j, hj⟩ := fun j hj => by simp [c, hj]
    have hx : x ∈ boxSet w S := by
      refine ⟨c, ?_, hc0, ?_⟩
      · intro j hj
        rw [hcS j hj]
        simp only [k]
        push_cast
        constructor
        · linarith [Int.ceil_lt_add_one (d ⟨j, hj⟩)]
        · linarith [Int.le_ceil (d ⟨j, hj⟩)]
      · rw [C.sum_restrict w S c hc0]
        have e1 : toReal x = toReal y - ∑ i : S, (k i : ℝ) • toReal (w i) := by
          rw [← C.toReal_sum_smul, ← C.toReal_sub]
        rw [e1, ← hd, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hcS i i.2, sub_smul]
    refine ⟨⟨x, hx⟩, ?_⟩
    simp only [φ]
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Submodule.mem_toAddSubgroup]
    have : -x + y = ∑ i : S, k i • w i := by simp only [x]; abel
    rw [this]
    exact Submodule.sum_mem _
      (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, i.2, rfl⟩))
end Mod_C_Box

end Stapledon123
