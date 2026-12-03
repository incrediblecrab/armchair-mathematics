import StapledonEhrhart.Counting
import StapledonEhrhart.Determinants
import StapledonEhrhart.ClassFunction
import StapledonEhrhart.Characters

/-!
# The witness satisfies Stapledon's hypotheses, and its Ehrhart series

* `isSetup`: ρW, ℓW and VW satisfy `IsSetup` (the 6 • e_i are integer combinations of vertices,
  so V spans ℝ^Idx).
* `fixedLatticePoints_eq`, `FixG_iff`, `FixR_*`: the lattice points of mP fixed by g = (p, z) are
  the points of the cone at height m whose Q part is fixed by p and whose R part is fixed by the
  explicit permutation of the R block.
* `paramRee`, `paramRo0`, `paramRez`, `paramRoz`: the fixed points of the R block for the four
  kinds of g (p even or odd, z = 1 or not).
* `ehrhart_of_params`: the Ehrhart series of g is the product of the series of the two blocks
  (P is the join of Q and R), and `gs_*` evaluate the factors as rational functions.
* `charpolyRev_*`: det(I − tρ(g)) for the representatives.
-/

namespace Stapledon122

open Finset Matrix Equiv
open scoped Pointwise

/-! ## Assembly: the witness satisfies the hypotheses, and its φ[t] -/

/-- Integer coefficients writing 6 • e_i as a combination of the vertices. -/
def spanCoeff : Idx → VIdx → ℤ
  | .inl (.inl a), .inr (.inl (.inr b)) => if b = a then 2 else 0
  | .inl (.inl a), .inr (.inl (.inl b)) => if b = a then -6 else 2
  | .inl (.inr 0), .inl _ => 3
  | .inl (.inr 0), .inr (.inl (.inr b)) => if b = 0 then -1 else 0
  | .inl (.inr 0), .inr (.inl (.inl b)) => if b = 0 then 0 else -1
  | .inl (.inr 1), .inl _ => 3
  | .inl (.inr 1), .inr (.inl (.inr b)) => if b = 0 then 1 else 0
  | .inl (.inr 1), .inr (.inl (.inl b)) => if b = 0 then 0 else 1
  | .inr (.inl j), .inr (.inr (.inl b)) => if b = j ∨ b = j + 1 then 3 else 0
  | .inr (.inr j), .inr (.inr (.inr b)) => if b = j ∨ b = j + 1 then 3 else 0
  | _, _ => 0

theorem spanCoeff_spec : ∀ i : Idx, ∑ k, spanCoeff i k • vert k = (6 : ℤ) • Pi.single i 1 := by
  decide +kernel

theorem span_top : Submodule.span ℝ (toReal '' (VW : Set (Idx → ℤ))) = ⊤ := by
  classical
  let S := Submodule.span ℝ (toReal '' (VW : Set (Idx → ℤ)))
  have hvert (k : VIdx) : toReal (vert k) ∈ S := by
    apply Submodule.subset_span
    exact ⟨vert k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, rfl⟩
  have hcomb (i : Idx) :
      ∑ k, (spanCoeff i k : ℝ) • toReal (vert k) =
        (6 : ℝ) • (Pi.single i 1 : Idx → ℝ) := by
    funext j
    have h := congrFun (spanCoeff_spec i) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul] at h
    have hr := congrArg (Int.castRingHom ℝ) h
    simp only [map_sum, map_mul] at hr
    by_cases hij : j = i
    · subst j
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toReal] using hr
    · simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toReal, Pi.single_apply,
        hij, Ne.symm hij] using hr
  have hsingle (i : Idx) : (Pi.single i 1 : Idx → ℝ) ∈ S := by
    have h6 : (6 : ℝ) • (Pi.single i 1 : Idx → ℝ) ∈ S := by
      rw [← hcomb i]
      exact S.sum_mem fun k _ => S.smul_mem _ (hvert k)
    simpa only [smul_smul, show (6 : ℝ)⁻¹ * 6 = 1 by norm_num, one_smul] using
      S.smul_mem ((6 : ℝ)⁻¹) h6
  apply top_unique
  intro x _
  change x ∈ S
  have hx : (∑ i, x i • (Pi.single i 1 : Idx → ℝ)) = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [Pi.smul_apply, smul_eq_mul]
    · intro i _ hij
      simp [Pi.smul_apply, Pi.single_apply, hij, Ne.symm hij]
    · simp
  rw [← hx]
  exact S.sum_mem fun i _ => S.smul_mem _ (hsingle i)

theorem isSetup : IsSetup ρW ℓW VW := by
  refine ⟨?_, ?_, ?_, span_top⟩
  · intro g v
    rw [ρW_mulVec]
    unfold dotProduct
    conv_lhs => rw [← Equiv.sum_comp (piG g)]
    have hinv (i : Idx) : (piG g)⁻¹ (piG g i) = i := (piG g).symm_apply_apply i
    simp only [Function.comp_apply, hinv, ℓW_inv]
  · intro u hu
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (show u ∈ univ.image vert from hu)
    exact height_one k
  · intro g u hu
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (show u ∈ univ.image vert from hu)
    obtain ⟨k', hk'⟩ := vert_inv g k
    rw [ρW_mulVec]
    exact Finset.mem_image.mpr ⟨k', Finset.mem_univ k', hk'⟩

/-! ### Fixed points -/

def FixG (g : G) (v : Idx → ℤ) : Prop := ∀ i, v (piG g i) = v i

abbrev RIdx := Fin 5 ⊕ Fin 5

def FixR (g : G) (r : RIdx → ℤ) : Prop := ∀ i, r (piR g i) = r i

def LR (r : RIdx → ℤ) : ℤ := ∑ j, r (.inl j) + ∑ j, r (.inr j)

theorem fixedLatticePoints_eq (g : G) (m : ℕ) :
    fixedLatticePoints ρW VW g m = {v | (InCone v ∧ FixG g v) ∧ ℓW ⬝ᵥ v = m} := by
  apply Set.ext
  intro v
  change (toReal v ∈ (m : ℝ) • polytope VW ∧ ρW g *ᵥ v = v) ↔
    (InCone v ∧ FixG g v) ∧ ℓW ⬝ᵥ v = m
  rw [mem_iff, ρW_mulVec]
  constructor
  · rintro ⟨⟨hc, hm⟩, hv⟩
    refine ⟨⟨hc, fun i => ?_⟩, hm⟩
    exact (congrFun hv (piG g i)).symm.trans (congrArg v ((piG g).symm_apply_apply i))
  · rintro ⟨⟨hc, hf⟩, hm⟩
    refine ⟨⟨hc, hm⟩, funext (fun i => ?_)⟩
    exact (hf ((piG g)⁻¹ i)).symm.trans (congrArg v ((piG g).apply_symm_apply i))

theorem FixG_iff (p : Perm (Fin 3)) (z : Multiplicative (ZMod 5)) (v : Idx → ℤ) :
    FixG (p, z) v ↔ FixQ p (fun a => v (.inl a)) ∧ FixR (p, z) (fun b => v (.inr b)) := by
  unfold FixG FixQ FixR
  constructor
  · intro h
    exact ⟨fun k => h (.inl (.inl k)), fun b => h (.inr b)⟩
  · rintro ⟨hq, hr⟩ ((k | k) | b)
    · exact hq k
    · rfl
    · exact hr b

private theorem fixR_blocks (p : Perm (Fin 3)) (z : Multiplicative (ZMod 5)) (r : RIdx → ℤ) :
    FixR (p, z) r ↔
      if Perm.sign p = 1 then
        (∀ k, r (.inl (rot z k)) = r (.inl k)) ∧ ∀ k, r (.inr (rot z k)) = r (.inr k)
      else
        (∀ k, r (.inr (rot z k)) = r (.inl k)) ∧ ∀ k, r (.inl (rot z k)) = r (.inr k) := by
  change (∀ i : RIdx, r ((if Perm.sign p = 1 then (1 : Perm RIdx)
    else Equiv.sumComm (Fin 5) (Fin 5)) (diagR (rot z) i)) = r i) ↔ _
  by_cases hp : Perm.sign p = 1
  · simp only [if_pos hp, Sum.forall] <;> rfl
  · simp only [if_neg hp, Sum.forall] <;> rfl

theorem FixR_even_one (p : Perm (Fin 3)) (hp : Perm.sign p = 1) (r : RIdx → ℤ) :
    FixR (p, 1) r ↔ True := by
  simp [fixR_blocks, hp]

theorem FixR_odd_one (p : Perm (Fin 3)) (hp : Perm.sign p = -1) (r : RIdx → ℤ) :
    FixR (p, 1) r ↔ ∀ k, r (.inr k) = r (.inl k) := by
  have hn : Perm.sign p ≠ 1 := by rw [hp]; decide
  rw [fixR_blocks, if_neg hn, map_one]
  exact ⟨fun h => h.1, fun h => ⟨h, fun k => (h k).symm⟩⟩

private theorem const_of_reach (s : Perm (Fin 5)) (c : Fin 5 → ℤ)
    (reach : ∀ k : Fin 5, ∃ n : Fin 5, (s ^ n.val) 0 = k)
    (h : ∀ k, c (s k) = c k) (k : Fin 5) : c k = c 0 := by
  have hpow (n : ℕ) : c ((s ^ n) 0) = c 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      simpa only [pow_succ', Perm.mul_apply] using (h ((s ^ n) 0)).trans ih
  obtain ⟨n, hn⟩ := reach k
  simpa only [hn] using hpow n.val

private theorem const_of_step (c : Fin 5 → ℤ) (h : ∀ k, c (k + 1) = c k) :
    ∀ k, c k = c 0 := by
  have hs : ∀ k : Fin 5, finRotate 5 k = k + 1 := by decide
  exact const_of_reach (finRotate 5) c (by decide)
    (fun k => by simpa only [hs] using h k)

private theorem const_of_double_rot (z : Multiplicative (ZMod 5)) (hz : z ≠ 1)
    (c : Fin 5 → ℤ) (h : ∀ k, c (rot z (rot z k)) = c k) : ∀ k, c k = c 0 := by
  have reach : ∀ u : Multiplicative (ZMod 5), u ≠ 1 → ∀ k : Fin 5,
      ∃ n : Fin 5, ((rot u ^ 2) ^ n.val) 0 = k := by decide +kernel
  exact const_of_reach (rot z ^ 2) c (reach z hz)
    (fun k => by simpa only [pow_two, Perm.mul_apply] using h k)

theorem FixR_even_ne (p : Perm (Fin 3)) (hp : Perm.sign p = 1) (z : Multiplicative (ZMod 5))
    (hz : z ≠ 1) (r : RIdx → ℤ) :
    FixR (p, z) r ↔ (∀ k, r (.inl (k + 1)) = r (.inl k)) ∧ ∀ k, r (.inr (k + 1)) = r (.inr k) := by
  have block (c : Fin 5 → ℤ) :
      (∀ k, c (rot z k) = c k) ↔ ∀ k, c (k + 1) = c k := by
    constructor
    · intro h k
      have hc := const_of_double_rot z hz c (fun j => (h (rot z j)).trans (h j))
      exact (hc (k + 1)).trans (hc k).symm
    · intro h k
      have hc := const_of_step c h
      exact (hc (rot z k)).trans (hc k).symm
  rw [fixR_blocks, if_pos hp]
  exact and_congr (block (fun k => r (.inl k))) (block (fun k => r (.inr k)))

theorem FixR_odd_ne (p : Perm (Fin 3)) (hp : Perm.sign p = -1) (z : Multiplicative (ZMod 5))
    (hz : z ≠ 1) (r : RIdx → ℤ) :
    FixR (p, z) r ↔ (∀ k, r (.inr k) = r (.inl k)) ∧ ∀ k, r (.inl (k + 1)) = r (.inl k) := by
  have hn : Perm.sign p ≠ 1 := by rw [hp]; decide
  rw [fixR_blocks, if_neg hn]
  constructor
  · rintro ⟨hl, hr⟩
    have hc := const_of_double_rot z hz (fun k => r (.inl k))
      (fun k => (hr (rot z k)).trans (hl k))
    exact ⟨fun k => (hr k).symm.trans ((hc (rot z k)).trans (hc k).symm),
      fun k => (hc (k + 1)).trans (hc k).symm⟩
  · rintro ⟨hs, hl⟩
    have hc := const_of_step (fun k => r (.inl k)) hl
    have he (k : Fin 5) : r (.inl (rot z k)) = r (.inl k) :=
      (hc (rot z k)).trans (hc k).symm
    exact ⟨fun k => (hs (rot z k)).trans (he k), fun k => (he k).trans (hs k).symm⟩

end Stapledon122

namespace Stapledon122

open Finset Matrix Equiv
open scoped Pointwise

/-! ### Parametrisations of the fixed points of R -/

def PR0 (r : RIdx → ℤ) : Prop := InConeR (fun j => r (.inl j)) ∧ InConeR (fun j => r (.inr j))

def paramRee : Param ((Box × (Fin 5 → ℕ)) × (Box × (Fin 5 → ℕ))) (RIdx → ℤ) PR0 LR :=
  (Param.sumElim paramR1 paramR1).mono (fun _ => Iff.rfl) (fun _ _ => rfl)

def paramRo0 : Param (Box × (Fin 5 → ℕ)) (RIdx → ℤ)
    (fun r => PR0 r ∧ ∀ k, r (.inr k) = r (.inl k)) LR where
  ψ s := Sum.elim (paramR1.ψ s) (paramR1.ψ s)
  d s := 2 * boxDeg s.1 + 2 * ∑ i, s.2 i
  inj := by
    intro s t h
    apply paramR1.inj
    exact funext fun j => congrFun h (.inl j)
  mem s := ⟨⟨paramR1.mem s, paramR1.mem s⟩, fun _ => rfl⟩
  surj r hr := by
    obtain ⟨s, hs⟩ := paramR1.surj (fun j => r (.inl j)) hr.1.1
    refine ⟨s, ?_⟩
    funext i
    rcases i with j | j
    · exact congrFun hs j
    · exact (congrFun hs j).trans (hr.2 j).symm
  deg s := by
    have h := paramR1.deg s
    change (∑ i, paramR1.ψ s i) = ((boxDeg s.1 + ∑ i, s.2 i : ℕ) : ℤ) at h
    change (∑ i, paramR1.ψ s i) + (∑ i, paramR1.ψ s i) =
      ((2 * boxDeg s.1 + 2 * ∑ i, s.2 i : ℕ) : ℤ)
    rw [h]
    push_cast <;> ring
  fin := finFib_prod (fun b : Box => 2 * boxDeg b) (fun y : Fin 5 → ℕ => 2 * ∑ i, y i)
    (finFib_fintype _) (finFib_pi 5 2 (by decide))

private theorem natConst_inConeR (n : ℕ) : InConeR (fun _ => (n : ℤ)) := by
  intro j
  change 0 ≤ (n : ℤ) + (n : ℤ)
  positivity

private theorem natConst_of_shift (c : Fin 5 → ℤ) (hc : InConeR c)
    (hs : ∀ k, c (k + 1) = c k) : ∃ n : ℕ, ∀ k, (n : ℤ) = c k := by
  have h1 : c 1 = c 0 := hs 0
  have h2 : c 2 = c 0 := (hs 1).trans h1
  have h3 : c 3 = c 0 := (hs 2).trans h2
  have h4 : c 4 = c 0 := (hs 3).trans h3
  have hn := hc 0
  change 0 ≤ c 0 + c 4 at hn
  have h0 : ((c 0).toNat : ℤ) = c 0 := Int.toNat_of_nonneg (by omega)
  refine ⟨(c 0).toNat, ?_⟩
  intro k
  rw [h0]
  fin_cases k <;> first | rfl | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm

def paramRez : Param (ℕ × ℕ) (RIdx → ℤ)
    (fun r => PR0 r ∧ (∀ k, r (.inl (k + 1)) = r (.inl k)) ∧ ∀ k, r (.inr (k + 1)) = r (.inr k))
    LR where
  ψ s := Sum.elim (fun _ => (s.1 : ℤ)) (fun _ => (s.2 : ℤ))
  d s := 5 * s.1 + 5 * s.2
  inj := by
    intro a b h
    apply Prod.ext
    · have h' : (a.1 : ℤ) = (b.1 : ℤ) := congrFun h (.inl 0)
      exact_mod_cast h'
    · have h' : (a.2 : ℤ) = (b.2 : ℤ) := congrFun h (.inr 0)
      exact_mod_cast h'
  mem s := ⟨⟨natConst_inConeR s.1, natConst_inConeR s.2⟩, fun _ => rfl, fun _ => rfl⟩
  surj r hr := by
    obtain ⟨a, ha⟩ := natConst_of_shift (fun k => r (.inl k)) hr.1.1 hr.2.1
    obtain ⟨b, hb⟩ := natConst_of_shift (fun k => r (.inr k)) hr.1.2 hr.2.2
    refine ⟨(a, b), ?_⟩
    funext i
    rcases i with k | k
    · exact ha k
    · exact hb k
  deg s := by
    change (∑ _ : Fin 5, (s.1 : ℤ)) + (∑ _ : Fin 5, (s.2 : ℤ)) =
      ((5 * s.1 + 5 * s.2 : ℕ) : ℤ)
    simp [Fin.sum_univ_succ, nsmul_eq_mul] <;> ring
  fin := finFib_prod _ _ (finFib_nat 5 (by decide)) (finFib_nat 5 (by decide))

def paramRoz : Param ℕ (RIdx → ℤ)
    (fun r => PR0 r ∧ (∀ k, r (.inr k) = r (.inl k)) ∧ ∀ k, r (.inl (k + 1)) = r (.inl k)) LR where
  ψ γ := Sum.elim (fun _ => (γ : ℤ)) (fun _ => (γ : ℤ))
  d γ := 10 * γ
  inj := by
    intro a b h
    have h' : (a : ℤ) = (b : ℤ) := congrFun h (.inl 0)
    exact_mod_cast h'
  mem s := ⟨⟨natConst_inConeR s, natConst_inConeR s⟩, fun _ => rfl, fun _ => rfl⟩
  surj r hr := by
    obtain ⟨a, ha⟩ := natConst_of_shift (fun k => r (.inl k)) hr.1.1 hr.2.2
    refine ⟨a, ?_⟩
    funext i
    rcases i with k | k
    · exact ha k
    · exact (ha k).trans (hr.2.1 k).symm
  deg s := by
    change (∑ _ : Fin 5, (s : ℤ)) + (∑ _ : Fin 5, (s : ℤ)) = ((10 * s : ℕ) : ℤ)
    simp [Fin.sum_univ_succ, nsmul_eq_mul] <;> ring
  fin := finFib_nat 10 (by decide)

/-! ### The Ehrhart series as a product -/

theorem ehrhart_of_params (p : Perm (Fin 3)) (z : Multiplicative (ZMod 5)) {SR : Type}
    {PR : (RIdx → ℤ) → Prop} (pr : Param SR (RIdx → ℤ) PR LR)
    (hPR : ∀ r, PR r ↔ PR0 r ∧ FixR (p, z) r) :
    ehrhartSeries ρW VW (p, z) = gs (dQ p) * gs pr.d := by
  let prm : Param (SQ p × SR) (Idx → ℤ) (fun v => InCone v ∧ FixG (p, z) v)
      (fun v => ℓW ⬝ᵥ v) :=
    (Param.sumElim (paramQ p) pr).mono (by
      intro v
      change ((InConeQ (fun a => v (.inl a)) ∧ FixQ p (fun a => v (.inl a))) ∧
        PR (fun b => v (.inr b))) ↔ InCone v ∧ FixG (p, z) v
      simp only [hPR, FixG_iff, InCone, PR0] <;> tauto) (by
      intro v _
      simpa only [LR, add_assoc] using (dot_ℓW v).symm)
  calc
    ehrhartSeries ρW VW (p, z) = gs prm.d := by
      apply PowerSeries.ext
      intro m
      simpa only [ehrhartSeries, gs, PowerSeries.coeff_mk, fixedLatticePoints_eq] using
        congrArg (fun n : ℕ => (n : ℤ)) (prm.ncard m)
    _ = _ := gs_prod (dQ p) pr.d (finFib_dQ p) pr.fin

private def SeriesCount {S : Type} (d : S → ℕ) (F : PowerSeries ℤ) : Prop :=
  gs d = F ∧ FinFib d

private theorem count_prod {S T : Type} {d : S → ℕ} {w : T → ℕ} {F H : PowerSeries ℤ}
    (h : SeriesCount d F) (k : SeriesCount w H) :
    SeriesCount (fun s : S × T => d s.1 + w s.2) (F * H) :=
  ⟨(gs_prod d w h.2 k.2).trans (congrArg₂ (· * ·) h.1 k.1), finFib_prod d w h.2 k.2⟩

private theorem count_sum {S T : Type} {d : S → ℕ} {w : T → ℕ} {F H : PowerSeries ℤ}
    (h : SeriesCount d F) (k : SeriesCount w H) :
    SeriesCount (Sum.elim d w) (F + H) :=
  ⟨(gs_sum d w h.2 k.2).trans (congrArg₂ (· + ·) h.1 k.1), finFib_sum d w h.2 k.2⟩

private theorem count_pull {S T : Type} {d : S → ℕ} {w : T → ℕ} {F : PowerSeries ℤ}
    (e : S ≃ T) (h : SeriesCount w F) (hd : ∀ s, d s = w (e s)) : SeriesCount d F := by
  have he (t : T) : d (e.symm t) = w t := by
    simpa only [Equiv.apply_symm_apply] using hd (e.symm t)
  exact ⟨(gs_congr w d e.symm he).trans h.1, finFib_congr w d e.symm he h.2⟩

private theorem count_nat (e : ℕ) (he : 0 < e) :
    SeriesCount (fun n : ℕ => e * n) (I e) :=
  ⟨gs_nat e he, finFib_nat e he⟩

private theorem count_pi (k e : ℕ) (he : 0 < e) :
    SeriesCount (fun y : Fin k → ℕ => e * ∑ i, y i) (I e ^ k) :=
  ⟨gs_pi k e he, finFib_pi k e he⟩

private theorem count_vec3 (a b c : ℕ) : SeriesCount (![a, b, c] : Fin 3 → ℕ)
    (PowerSeries.X ^ a + PowerSeries.X ^ b + PowerSeries.X ^ c) := by
  refine ⟨?_, finFib_fintype _⟩
  simp only [gs_fintype, Fin.sum_univ_three,
    show (![a, b, c] : Fin 3 → ℕ) 0 = a from rfl,
    show (![a, b, c] : Fin 3 → ℕ) 1 = b from rfl,
    show (![a, b, c] : Fin 3 → ℕ) 2 = c from rfl] <;> ac_rfl

private theorem count_vec2 (a b : ℕ) : SeriesCount (![a, b] : Fin 2 → ℕ)
    (PowerSeries.X ^ a + PowerSeries.X ^ b) := by
  refine ⟨?_, finFib_fintype _⟩
  rw [gs_fintype, Fin.sum_univ_two] <;> rfl

theorem gs_dQ (p : Perm (Fin 3)) (G0 G1 : PowerSeries ℤ)
    (h0 : gs (fun t : Tp p 0 => dT t) = G0) (h1 : gs (fun t : Tp p 1 => dT t) = G1)
    (f0 : FinFib (fun t : Tp p 0 => dT t)) (f1 : FinFib (fun t : Tp p 1 => dT t)) :
    gs (dQ p) = (1 + 2 * PowerSeries.X) * I 1 * G0
      + (2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * I 1 * G1 := by
  let l (s : Fin 3 × ℕ × Tp p 0) := (![0, 1, 1] : Fin 3 → ℕ) s.1 + (s.2.1 + dT s.2.2)
  let r (s : Fin 3 × ℕ × Tp p 1) := (![2, 2, 3] : Fin 3 → ℕ) s.1 + (s.2.1 + dT s.2.2)
  have hd : dQ p = Sum.elim l r := by
    funext u
    rcases u with ⟨t, n, s⟩ | ⟨t, n, s⟩
    · have ht : (t.val + 1) / 2 = (![0, 1, 1] : Fin 3 → ℕ) t := by fin_cases t <;> rfl
      change (t.val + 1) / 2 + n + dT s = (![0, 1, 1] : Fin 3 → ℕ) t + (n + dT s)
      rw [ht, Nat.add_assoc]
    · have ht : (t.val + 4) / 2 = (![2, 2, 3] : Fin 3 → ℕ) t := by fin_cases t <;> rfl
      change (t.val + 4) / 2 + n + dT s = (![2, 2, 3] : Fin 3 → ℕ) t + (n + dT s)
      rw [ht, Nat.add_assoc]
  have hn : SeriesCount (fun n : ℕ => n) (I 1) := by
    simpa only [one_mul] using count_nat 1 (by decide)
  have c0 : SeriesCount (fun t : Tp p 0 => dT t) G0 := ⟨h0, f0⟩
  have c1 : SeriesCount (fun t : Tp p 1 => dT t) G1 := ⟨h1, f1⟩
  have h := count_sum (count_prod (count_vec3 0 1 1) (count_prod hn c0))
    (count_prod (count_vec3 2 2 3) (count_prod hn c1))
  rw [hd]
  exact h.1.trans (by ring)

theorem gsT_one_0 : gs (fun t : Tp 1 0 => dT t) = (1 + 2 * PowerSeries.X) * I 1 ^ 4 ∧
    FinFib (fun t : Tp 1 0 => dT t) := by
  obtain ⟨e, he⟩ := tp1_0
  have h := count_pull e (count_prod (count_vec3 0 1 1) (count_pi 4 1 (by decide))) he
  exact ⟨h.1.trans (by ring), h.2⟩

theorem gsT_one_1 : gs (fun t : Tp 1 1 => dT t) = (2 + PowerSeries.X) * I 1 ^ 4 ∧
    FinFib (fun t : Tp 1 1 => dT t) := by
  obtain ⟨e, he⟩ := tp1_1
  have h := count_pull e (count_prod (count_vec3 0 0 1) (count_pi 4 1 (by decide))) he
  exact ⟨h.1.trans (by ring), h.2⟩

set_option maxHeartbeats 2000000 in
private theorem count_swap (a b : ℕ) :
    SeriesCount
      (Sum.elim (fun s : (Fin 2 → ℕ) × ℕ => 1 * (∑ i, s.1 i) + 2 * s.2)
        (fun s : Fin 2 × (ℕ × (Fin 2 → ℕ)) =>
          (![a, b] : Fin 2 → ℕ) s.1 + (1 * s.2.1 + 2 * ∑ i, s.2.2 i)))
      (I 1 ^ 2 * I 2 + (PowerSeries.X ^ a + PowerSeries.X ^ b) * (I 1 * I 2 ^ 2)) := by
  have hl := count_prod (count_pi 2 1 (by decide)) (count_nat 2 (by decide))
  have ht := count_prod (count_nat 1 (by decide)) (count_pi 2 2 (by decide))
  have hr := count_prod (count_vec2 a b) ht
  have h := count_sum hl hr
  exact h

theorem gsT_swap_0 : gs (fun t : Tp (swap 0 1) 0 => dT t) =
    I 1 ^ 2 * I 2 + 2 * PowerSeries.X ^ 2 * (I 1 * I 2 ^ 2) ∧
    FinFib (fun t : Tp (swap 0 1) 0 => dT t) := by
  obtain ⟨e, he⟩ := tps_0
  have h := count_pull e (count_swap 2 2) he
  exact ⟨h.1.trans (by ring), h.2⟩

theorem gsT_swap_1 : gs (fun t : Tp (swap 0 1) 1 => dT t) =
    I 1 ^ 2 * I 2 + (1 + PowerSeries.X ^ 2) * (I 1 * I 2 ^ 2) ∧
    FinFib (fun t : Tp (swap 0 1) 1 => dT t) := by
  obtain ⟨e, he⟩ := tps_1
  have h := count_pull e (count_swap 0 2) he
  exact ⟨h.1.trans (by ring), h.2⟩

theorem gsT_cyc_0 : gs (fun t : Tp (finRotate 3) 0 => dT t) =
    (1 + 2 * PowerSeries.X ^ 3) * I 3 ^ 2 ∧ FinFib (fun t : Tp (finRotate 3) 0 => dT t) := by
  obtain ⟨e, he⟩ := tpc_0
  have h := count_pull e (count_prod (count_vec3 0 3 3) (count_pi 2 3 (by decide))) he
  exact ⟨h.1.trans (by ring), h.2⟩

theorem gsT_cyc_1 : gs (fun t : Tp (finRotate 3) 1 => dT t) =
    (2 + PowerSeries.X ^ 3) * I 3 ^ 2 ∧ FinFib (fun t : Tp (finRotate 3) 1 => dT t) := by
  obtain ⟨e, he⟩ := tpc_1
  have h := count_pull e (count_prod (count_vec3 0 0 3) (count_pi 2 3 (by decide))) he
  exact ⟨h.1.trans (by ring), h.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem gs_box_scaled (e : ℕ) : gs (fun b : Box => e * boxDeg b) =
    1 + 10 * PowerSeries.X ^ e + 5 * PowerSeries.X ^ (e * 2) := by
  have hb : ∀ b : Box, boxDeg b = 0 ∨ boxDeg b = 1 ∨ boxDeg b = 2 := by decide +kernel
  have c0 : (univ.filter (fun b : Box => boxDeg b = 0)).card = 1 := by decide +kernel
  have c1 : (univ.filter (fun b : Box => boxDeg b = 1)).card = 10 := by decide +kernel
  have c2 : (univ.filter (fun b : Box => boxDeg b = 2)).card = 5 := by decide +kernel
  let term (j : ℕ) (b : Box) : PowerSeries ℤ :=
    if boxDeg b = j then PowerSeries.X ^ (e * j) else 0
  have hsplit (b : Box) : (PowerSeries.X : PowerSeries ℤ) ^ (e * boxDeg b) =
      term 0 b + term 1 b + term 2 b := by
    rcases hb b with h | h | h <;> simp [term, h]
  have hs (j : ℕ) : (∑ b : Box, term j b) =
      ((univ.filter (fun b : Box => boxDeg b = j)).card : PowerSeries ℤ) *
        PowerSeries.X ^ (e * j) := by
    calc
      _ = ∑ _b ∈ univ.filter (fun b : Box => boxDeg b = j),
          (PowerSeries.X : PowerSeries ℤ) ^ (e * j) := by simp only [term, Finset.sum_filter]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  calc
    gs (fun b : Box => e * boxDeg b) = ∑ b : Box, (term 0 b + term 1 b + term 2 b) := by
      rw [gs_fintype]
      exact Finset.sum_congr rfl (fun b _ => hsplit b)
    _ = _ := by
      simp only [Finset.sum_add_distrib, hs, c0, c1, c2] <;> norm_num

theorem gs_box : gs boxDeg = 1 + 10 * PowerSeries.X + 5 * PowerSeries.X ^ 2 := by
  simpa only [one_mul, pow_one] using gs_box_scaled 1

theorem gs_Ree : gs paramRee.d =
    ((1 + 10 * PowerSeries.X + 5 * PowerSeries.X ^ 2) * I 1 ^ 5) ^ 2 := by
  have hb : SeriesCount boxDeg (1 + 10 * PowerSeries.X + 5 * PowerSeries.X ^ 2) :=
    ⟨gs_box, finFib_fintype _⟩
  have hy : SeriesCount (fun y : Fin 5 → ℕ => ∑ i, y i) (I 1 ^ 5) := by
    simpa only [one_mul] using count_pi 5 1 (by decide)
  have h := count_prod hb hy
  exact (count_prod h h).1.trans (pow_two _).symm

theorem gs_Ro0 : gs paramRo0.d =
    (1 + 10 * PowerSeries.X ^ 2 + 5 * PowerSeries.X ^ 4) * I 2 ^ 5 := by
  have hb : SeriesCount (fun b : Box => 2 * boxDeg b)
      (1 + 10 * PowerSeries.X ^ 2 + 5 * PowerSeries.X ^ 4) :=
    ⟨gs_box_scaled 2, finFib_fintype _⟩
  exact (count_prod hb (count_pi 5 2 (by decide))).1

theorem gs_Rez : gs paramRez.d = I 5 ^ 2 := by
  have h := count_nat 5 (by decide)
  exact (count_prod h h).1.trans (pow_two _).symm

theorem gs_Roz : gs paramRoz.d = I 10 := by
  exact gs_nat 10 (by decide)

end Stapledon122

namespace Stapledon122

open Finset Matrix Equiv
open scoped Pointwise

/-! ### det(I − t ρ(g)) -/

theorem charpolyRev_ρW (p : Perm (Fin 3)) (z : Multiplicative (ZMod 5)) :
    (ρW (p, z)).charpolyRev = (p⁻¹.permMatrix ℤ).charpolyRev * (1 - Polynomial.X) ^ 2 *
      ((piR (p, z))⁻¹.permMatrix ℤ).charpolyRev := by
  have hG : (piG (p, z))⁻¹ =
      Perm.sumCongr (Perm.sumCongr p⁻¹ (1 : Perm (Fin 2))) ((piR (p, z))⁻¹) := by
    apply Equiv.ext
    intro i
    rcases i with (i | i) | i <;> rfl
  have hI : (1 : Perm (Fin 2)).permMatrix ℤ = 1 := by decide
  change ((piG (p, z))⁻¹.permMatrix ℤ).charpolyRev = _
  rw [hG]
  simp only [permMatrix_sumCongr, charpolyRev_fromBlocks_diag, hI, charpolyRev_one,
    Fintype.card_fin]

private def a3RotationIndex (z : Multiplicative (ZMod 5)) : Fin 5 :=
  ⟨(Multiplicative.toAdd z).val, (Multiplicative.toAdd z).val_lt⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem a3RBlocks : ∀ (p : Perm (Fin 3)) (z : Multiplicative (ZMod 5)),
    (piR (p, z))⁻¹.permMatrix ℤ =
      if Perm.sign p = 1 then fromBlocks (Ak (a3RotationIndex z)) 0 0 (Ak (a3RotationIndex z))
      else fromBlocks 0 (Ak (a3RotationIndex z)) (Ak (a3RotationIndex z)) 0 := by
  decide +kernel

theorem charpolyRev_R (p : Perm (Fin 3)) (z : Multiplicative (ZMod 5)) :
    ((piR (p, z))⁻¹.permMatrix ℤ).charpolyRev =
      if Perm.sign p = 1 then
        (if z = 1 then (1 - Polynomial.X) ^ 10 else (1 - Polynomial.X ^ 5) ^ 2)
      else (if z = 1 then (1 - Polynomial.X ^ 2) ^ 5 else 1 - Polynomial.X ^ 10) := by
  have hzero : ∀ t, a3RotationIndex t = 0 ↔ t = 1 := by decide
  have hsquare : ∀ k : Fin 5, Ak k * Ak k = Ak (k + k) := by decide +kernel
  have hdouble : ∀ k : Fin 5, k ≠ 0 → k + k ≠ 0 := by decide
  rw [a3RBlocks p z]
  by_cases hp : Perm.sign p = 1
  · simp only [if_pos hp, charpolyRev_fromBlocks_diag]
    unfold Matrix.charpolyRev
    by_cases hz : z = 1
    · simp only [if_pos hz, (hzero z).2 hz, det_A0, ← pow_add]
    · have hk : a3RotationIndex z ≠ 0 := fun h => hz ((hzero z).1 h)
      simp only [if_neg hz, det_Ak _ hk, pow_two]
  · simp only [if_neg hp, charpolyRev_fromBlocks_anti, hsquare]
    by_cases hz : z = 1
    · simp only [if_pos hz, (hzero z).2 hz, add_zero, det_A0]
    · have hk : a3RotationIndex z ≠ 0 := fun h => hz ((hzero z).1 h)
      simp only [if_neg hz, det_Ak _ (hdouble _ hk), ← pow_mul]

theorem charpolyRev_Q1 : ((1 : Perm (Fin 3))⁻¹.permMatrix ℤ).charpolyRev = (1 - Polynomial.X) ^ 3 := by
  have h : (1 : Perm (Fin 3))⁻¹.permMatrix ℤ = 1 := by decide
  simp only [h, charpolyRev_one, Fintype.card_fin]

theorem charpolyRev_Qswap : ((swap (0 : Fin 3) 1)⁻¹.permMatrix ℤ).charpolyRev =
    (1 - Polynomial.X) ^ 2 * (1 + Polynomial.X) := by
  have h : (swap (0 : Fin 3) 1)⁻¹.permMatrix ℤ = !![0, 1, 0; 1, 0, 0; 0, 0, 1] := by decide
  rw [h, charpolyRev_swap]

theorem charpolyRev_Qcyc : ((finRotate 3)⁻¹.permMatrix ℤ).charpolyRev = 1 - Polynomial.X ^ 3 := by
  have h : (finRotate 3)⁻¹.permMatrix ℤ = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by decide
  rw [h, charpolyRev_cyc]

end Stapledon122
