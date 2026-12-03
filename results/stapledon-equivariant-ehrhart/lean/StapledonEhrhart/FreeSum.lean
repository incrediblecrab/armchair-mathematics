import StapledonEhrhart.Statement124
import StapledonEhrhart.Geometry

/-!
# The witness for Conjecture 12.4: the free sum of Stapledon's Example 7.6 and a simplex

Coordinates on M′ = ℤ^(Ix n), Ix n = Fin 3 ⊕ (Fin n ⊕ Unit):
* the cube block: N = {(x, y, z) ∈ ℤ³ : x ≡ y ≡ z mod 2} in the basis (1, 1, 1), (0, 2, 0),
  (0, 0, 2), so u ∈ ℤ³ is the point (x, y, z) = (u₀, u₀ + 2u₁, u₀ + 2u₂) (`xyz`);
* the simplex block K ≅ ℤⁿ;
* the height.
E = [−1, 1]³ is the cube with vertices (±1, ±1, ±1) ∈ N (`cubeVert`), which is Stapledon's
Example 7.6 (arXiv:1003.5875v3, page 22: in his basis the cube's vertices are ±(0,0,1), ±(1,0,1),
±(0,1,1), ±(1,1,1) of ℤ³). Q = conv(e₁, …, eₙ, −w) ⊆ ℝⁿ (`simpVert`) is the simplex on the images
of the basis vectors of ℤ^(n+1)/ℤ(w, 1). P = conv((E × 0 × 1) ∪ (0 × Q × 1)) is the free sum E ⊕ Q
at height 1. G = C₂ = ⟨σ⟩, σ negates x and fixes everything else: on u it is S3 (u ↦ (−u₀, u₀ + u₁,
u₀ + u₂)).

* `isSetup`: the hypotheses of §4 (`IsSetup`).
* `mem_iff`: a lattice point (u, v, h) lies in mP exactly when h = m and (v, h − ‖x‖_∞) lies in the
  cone over Q (`CQ`); ‖x‖_∞ = max(|x|, |y|, |z|) is the gauge of E (`gauge`). One direction: the
  cone `InCone` (6(n+1) facet inequalities) is convex and contains the vertices. The other: explicit
  nonnegative weights on the vertices (`wts`).
* `z0_interior`: the origin (0, 0, 1) is a G-fixed lattice point in `intrinsicInterior ℝ P`.
-/

namespace Stapledon124

open Stapledon122 (toReal polytope fixedLatticePoints ehrhartSeries phiSeries phi IsSetup)
open Stapledon122 (mem_smul_convexHull_of_weights)
open Finset Matrix
open scoped Pointwise

/-- Index set of M′ = ℤ³ ⊕ ℤⁿ ⊕ ℤ. -/
abbrev Ix (n : ℕ) := Fin 3 ⊕ (Fin n ⊕ Unit)

section Coords
variable {n : ℕ} {R : Type}

/-- The cube block. -/
def cu (y : Ix n → R) : Fin 3 → R := fun i => y (.inl i)
/-- The simplex block. -/
def qv (y : Ix n → R) : Fin n → R := fun j => y (.inr (.inl j))
/-- The height. -/
def ht (y : Ix n → R) : R := y (.inr (.inr ()))

/-- The coordinates (x, y, z) = (u₀, u₀ + 2u₁, u₀ + 2u₂) of the point u of N. -/
def xyz [Ring R] (u : Fin 3 → R) : Fin 3 → R := ![u 0, u 0 + 2 * u 1, u 0 + 2 * u 2]

/-- The gauge of the cube E = [−1, 1]³: max(|x|, |y|, |z|). -/
def gauge [Ring R] [LinearOrder R] (u : Fin 3 → R) : R :=
  max |xyz u 0| (max |xyz u 1| |xyz u 2|)

theorem xyz0 [Ring R] (u : Fin 3 → R) : xyz u 0 = u 0 := rfl
theorem xyz1 [Ring R] (u : Fin 3 → R) : xyz u 1 = u 0 + 2 * u 1 := rfl
theorem xyz2 [Ring R] (u : Fin 3 → R) : xyz u 2 = u 0 + 2 * u 2 := rfl

end Coords

/-! ## The witness -/

section Witness
variable {n : ℕ} (w : Fin n → ℕ)

/-- W = 1 + Σ w_j, the sum of the weights including the eliminated weight 1. -/
def Wt : ℕ := 1 + ∑ j, w j

/-- ±1. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

abbrev CIdx := Bool × Bool × Bool

/-- The vertex (sgn a, sgn b, sgn c) of the cube, in the basis (1,1,1), (0,2,0), (0,0,2) of N. -/
def cubeVert (c : CIdx) : Fin 3 → ℤ :=
  ![sgn c.1, if c.2.1 = c.1 then 0 else sgn c.2.1, if c.2.2 = c.1 then 0 else sgn c.2.2]

/-- The vertices of Q: e_k and −w. -/
def simpVert : Option (Fin n) → Fin n → ℤ
  | none => fun j => -(w j : ℤ)
  | some k => Pi.single k 1

abbrev VIdx (n : ℕ) := CIdx ⊕ Option (Fin n)

/-- The vertices of P, at height 1. -/
def vert : VIdx n → Ix n → ℤ
  | .inl c => Sum.elim (cubeVert c) (Sum.elim 0 (fun _ => 1))
  | .inr o => Sum.elim 0 (Sum.elim (simpVert w o) (fun _ => 1))

def VW : Finset (Ix n → ℤ) := Finset.univ.image (vert w)

end Witness

/-- The height function. -/
def ℓW (n : ℕ) : Ix n → ℤ := Sum.elim 0 (Sum.elim 0 (fun _ => 1))

/-- σ on N in the basis (1,1,1), (0,2,0), (0,0,2): (x, y, z) ↦ (−x, y, z). -/
def S3 : Matrix (Fin 3) (Fin 3) ℤ := !![-1, 0, 0; 1, 1, 0; 1, 0, 1]

def Sσ (n : ℕ) : Matrix (Ix n) (Ix n) ℤ := Matrix.fromBlocks S3 0 0 1

abbrev C2 := Multiplicative (ZMod 2)

def σ : C2 := Multiplicative.ofAdd 1

theorem C2_cases : ∀ g : C2, g = 1 ∨ g = σ := by decide

theorem σ_ne_one : σ ≠ 1 := by decide

theorem σ_mul_σ : σ * σ = 1 := by decide

theorem S3_mul_S3 : S3 * S3 = 1 := by decide

theorem Sσ_mul (n : ℕ) : Sσ n * Sσ n = 1 := by
  simp [Sσ, Matrix.fromBlocks_multiply, S3_mul_S3, Matrix.fromBlocks_one]

/-- The representation of C₂ on M′. -/
def ρW (n : ℕ) : C2 →* Matrix (Ix n) (Ix n) ℤ where
  toFun g := if g = 1 then 1 else Sσ n
  map_one' := if_pos rfl
  map_mul' g h := by
    rcases C2_cases g with rfl | rfl <;> rcases C2_cases h with rfl | rfl <;>
      simp [σ_ne_one, σ_mul_σ, Sσ_mul]

theorem ρW_one (n : ℕ) : ρW n 1 = 1 := by simp [ρW]

theorem ρW_σ (n : ℕ) : ρW n σ = Sσ n := by simp [ρW, σ_ne_one]

theorem S3_mulVec (u : Fin 3 → ℤ) : S3 *ᵥ u = ![-u 0, u 0 + u 1, u 0 + u 2] := by
  funext i
  fin_cases i <;> simp [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem Sσ_mulVec {n : ℕ} (y : Ix n → ℤ) :
    Sσ n *ᵥ y = Sum.elim (S3 *ᵥ cu y) (fun j => y (.inr j)) := by
  funext i
  rcases i with i | i <;> simp [Sσ, Matrix.fromBlocks_mulVec, cu, Function.comp_def] <;> rfl

theorem ℓW_dot {n : ℕ} (y : Ix n → ℤ) : ℓW n ⬝ᵥ y = ht y := by
  simp [ℓW, ht, dotProduct, Fintype.sum_sum_type]

/-- The fixed points of g on the cube block: everything for g = 1, u₀ = 0 for σ. -/
def FixU (g : C2) (u : Fin 3 → ℤ) : Prop := g = 1 ∨ u 0 = 0

theorem fixed_iff {n : ℕ} (g : C2) (z : Ix n → ℤ) : ρW n g *ᵥ z = z ↔ FixU g (cu z) := by
  rcases C2_cases g with rfl | rfl
  · simp [ρW_one, FixU]
  · rw [ρW_σ, Sσ_mulVec]
    simp only [FixU, σ_ne_one, false_or]
    constructor
    · intro h
      have := congrFun h (.inl 0)
      simp [S3_mulVec, cu] at this
      simp only [cu]
      omega
    · intro h
      have h' : z (.inl 0) = 0 := h
      funext i
      rcases i with i | i
      · fin_cases i <;> simp [S3_mulVec, cu, h']
      · rfl

/-! ## The hypotheses of §4 -/

section Setup
variable {n : ℕ} (w : Fin n → ℕ)

theorem cubeVert_flip : ∀ c : CIdx, S3 *ᵥ cubeVert c = cubeVert (!c.1, c.2) := by
  rintro ⟨a, b, c⟩
  rw [S3_mulVec]
  cases a <;> cases b <;> cases c <;> decide

theorem σ_vert (k : VIdx n) : ∃ k', Sσ n *ᵥ vert w k = vert w k' := by
  rcases k with c | o
  · refine ⟨.inl (!c.1, c.2), ?_⟩
    rw [Sσ_mulVec]
    funext i
    rcases i with i | i
    · simp only [Sum.elim_inl, cu, vert]
      exact congrFun (cubeVert_flip c) i
    · rfl
  · refine ⟨.inr o, ?_⟩
    rw [Sσ_mulVec]
    funext i
    rcases i with i | i
    · have hc : cu (vert w (.inr o)) = 0 := rfl
      simp only [Sum.elim_inl]
      rw [hc, Matrix.mulVec_zero]
      rfl
    · rfl

theorem vert_mem (k : VIdx n) : vert w k ∈ VW w :=
  Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩

theorem span_top :
    Submodule.span ℝ (toReal '' (VW w : Set (Ix n → ℤ))) = ⊤ := by
  classical
  let S := Submodule.span ℝ (toReal '' (VW w : Set (Ix n → ℤ)))
  have hv (k : VIdx n) : toReal (vert w k) ∈ S :=
    Submodule.subset_span ⟨vert w k, vert_mem w k, rfl⟩
  have hh : (Pi.single (.inr (.inr ())) 1 : Ix n → ℝ) ∈ S := by
    have e : (Pi.single (.inr (.inr ())) 1 : Ix n → ℝ) = (1 / 2 : ℝ) •
        (toReal (vert w (.inl (true, true, true))) + toReal (vert w (.inl (false, false, false)))) := by
      funext i
      rcases i with i | j | u
      · fin_cases i <;> simp [vert, cubeVert, sgn, toReal, Pi.single_apply]
      · simp [vert, toReal, Pi.single_apply]
      · norm_num [vert, toReal, Pi.single_apply]
    rw [e]
    exact S.smul_mem _ (S.add_mem (hv _) (hv _))
  have h0 : (Pi.single (.inl 0) 1 : Ix n → ℝ) ∈ S := by
    have e : (Pi.single (.inl 0) 1 : Ix n → ℝ) =
        toReal (vert w (.inl (true, true, true))) - Pi.single (.inr (.inr ())) 1 := by
      funext i
      rcases i with i | j | u
      · fin_cases i <;> simp [vert, cubeVert, sgn, toReal, Pi.single_apply]
      · simp [vert, toReal, Pi.single_apply]
      · simp [vert, toReal, Pi.single_apply]
    rw [e]
    exact S.sub_mem (hv _) hh
  have h1 : (Pi.single (.inl 1) 1 : Ix n → ℝ) ∈ S := by
    have e : (Pi.single (.inl 1) 1 : Ix n → ℝ) =
        toReal (vert w (.inl (false, true, false))) - Pi.single (.inr (.inr ())) 1 +
          Pi.single (.inl 0) 1 := by
      funext i
      rcases i with i | j | u
      · fin_cases i <;> simp [vert, cubeVert, sgn, toReal, Pi.single_apply]
      · simp [vert, toReal, Pi.single_apply]
      · simp [vert, toReal, Pi.single_apply]
    rw [e]
    exact S.add_mem (S.sub_mem (hv _) hh) h0
  have h2 : (Pi.single (.inl 2) 1 : Ix n → ℝ) ∈ S := by
    have e : (Pi.single (.inl 2) 1 : Ix n → ℝ) =
        toReal (vert w (.inl (false, false, true))) - Pi.single (.inr (.inr ())) 1 +
          Pi.single (.inl 0) 1 := by
      funext i
      rcases i with i | j | u
      · fin_cases i <;> simp [vert, cubeVert, sgn, toReal, Pi.single_apply]
      · simp [vert, toReal, Pi.single_apply]
      · simp [vert, toReal, Pi.single_apply]
    rw [e]
    exact S.add_mem (S.sub_mem (hv _) hh) h0
  have hq (j : Fin n) : (Pi.single (.inr (.inl j)) 1 : Ix n → ℝ) ∈ S := by
    have e : (Pi.single (.inr (.inl j)) 1 : Ix n → ℝ) =
        toReal (vert w (.inr (some j))) - Pi.single (.inr (.inr ())) 1 := by
      funext i
      rcases i with i | k | u
      · simp [vert, toReal, Pi.single_apply]
      · by_cases hk : k = j
        · subst hk
          simp [vert, simpVert, toReal, Pi.single_apply]
        · simp [vert, simpVert, toReal, Pi.single_apply, hk]
      · simp [vert, toReal, Pi.single_apply]
    rw [e]
    exact S.sub_mem (hv _) hh
  have hsingle (i : Ix n) : (Pi.single i 1 : Ix n → ℝ) ∈ S := by
    rcases i with i | j | u
    · fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · exact hq j
    · exact hh
  apply top_unique
  intro x _
  change x ∈ S
  have hx : (∑ i, x i • (Pi.single i 1 : Ix n → ℝ)) = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [Pi.smul_apply, smul_eq_mul]
    · intro i _ hij
      simp [Pi.smul_apply, Pi.single_apply, hij, Ne.symm hij]
    · simp
  rw [← hx]
  exact S.sum_mem fun i _ => S.smul_mem _ (hsingle i)

theorem isSetup : IsSetup (ρW n) (ℓW n) (VW w) := by
  refine ⟨?_, ?_, ?_, span_top w⟩
  · intro g v
    rcases C2_cases g with rfl | rfl
    · simp [ρW_one]
    · rw [ρW_σ, ℓW_dot, ℓW_dot, Sσ_mulVec]
      rfl
  · intro u hu
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
    rw [ℓW_dot]
    rcases k with c | o <;> rfl
  · intro g u hu
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
    rcases C2_cases g with rfl | rfl
    · simpa [ρW_one] using vert_mem w k
    · obtain ⟨k', hk'⟩ := σ_vert w k
      rw [ρW_σ, hk']
      exact vert_mem w k'

end Setup

/-! ## The cone over P -/

section Cone
variable {n : ℕ} (w : Fin n → ℕ)

/-- The cone over Q = conv(e₁, …, eₙ, −w) at height s: with D = s − Σ v (the weight of the
vertex −w is D / W), D ≥ 0 and W v_k + w_k D ≥ 0 for every k (the weight of e_k is v_k + w_k D/W). -/
def CQ {R : Type} [Ring R] [LinearOrder R] (v : Fin n → R) (s : R) : Prop :=
  0 ≤ s - ∑ j, v j ∧ ∀ k, 0 ≤ (Wt w : R) * v k + (w k : R) * (s - ∑ j, v j)

/-- The cone over P, by its 6(n + 1) facet inequalities CQ(v, h ∓ x_i). -/
def InCone {R : Type} [Ring R] [LinearOrder R] (y : Ix n → R) : Prop :=
  ∀ i : Fin 3, CQ w (qv y) (ht y - xyz (cu y) i) ∧ CQ w (qv y) (ht y + xyz (cu y) i)

theorem Wt_real : (Wt w : ℝ) = 1 + ∑ j, (w j : ℝ) := by
  simp [Wt]

theorem Wt_int : (Wt w : ℤ) = 1 + ∑ j, (w j : ℤ) := by
  simp [Wt]

theorem Wt_pos : 0 < Wt w := by
  unfold Wt
  omega

theorem CQ_mix {v v' : Fin n → ℝ} {s s' a b : ℝ} (h : CQ w v s) (h' : CQ w v' s')
    (ha : 0 ≤ a) (hb : 0 ≤ b) : CQ w (a • v + b • v') (a * s + b * s') := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  have hs : ∑ j, (a • v + b • v') j = a * ∑ j, v j + b * ∑ j, v' j := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨?_, fun k => ?_⟩
  · rw [hs]
    nlinarith [mul_nonneg ha h1, mul_nonneg hb h1']
  · rw [hs]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg ha (h2 k), mul_nonneg hb (h2' k)]

theorem InCone_mix {y y' : Ix n → ℝ} (h : InCone w y) (h' : InCone w y') {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : InCone w (a • y + b • y') := by
  intro i
  have hq : qv (a • y + b • y') = a • qv y + b • qv y' := rfl
  have hm : ht (a • y + b • y') - xyz (cu (a • y + b • y')) i =
      a * (ht y - xyz (cu y) i) + b * (ht y' - xyz (cu y') i) := by
    fin_cases i <;> simp [ht, xyz, cu] <;> ring
  have hp : ht (a • y + b • y') + xyz (cu (a • y + b • y')) i =
      a * (ht y + xyz (cu y) i) + b * (ht y' + xyz (cu y') i) := by
    fin_cases i <;> simp [ht, xyz, cu] <;> ring
  refine ⟨?_, ?_⟩
  · rw [hq, hm]
    exact CQ_mix w (h i).1 (h' i).1 ha hb
  · rw [hq, hp]
    exact CQ_mix w (h i).2 (h' i).2 ha hb

theorem CQ_cast (v : Fin n → ℤ) (s : ℤ) :
    CQ w (fun j => (v j : ℝ)) (s : ℝ) ↔ CQ w v s := by
  unfold CQ
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun k => ?_⟩
    · have : ((s - ∑ j, v j : ℤ) : ℝ) ≥ 0 := by push_cast; linarith
      exact_mod_cast this
    · have : (((Wt w : ℤ) * v k + (w k : ℤ) * (s - ∑ j, v j) : ℤ) : ℝ) ≥ 0 := by
        push_cast; linarith [h2 k]
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun k => ?_⟩
    · have : ((s - ∑ j, v j : ℤ) : ℝ) ≥ 0 := by exact_mod_cast h1
      push_cast at this
      linarith
    · have : (((Wt w : ℤ) * v k + (w k : ℤ) * (s - ∑ j, v j) : ℤ) : ℝ) ≥ 0 := by
        exact_mod_cast h2 k
      push_cast at this
      linarith

theorem xyz_cast (u : Fin 3 → ℤ) (i : Fin 3) :
    xyz (fun k => (u k : ℝ)) i = ((xyz u i : ℤ) : ℝ) := by
  fin_cases i <;> simp [xyz]

theorem gauge_cast (u : Fin 3 → ℤ) : gauge (fun k => (u k : ℝ)) = ((gauge u : ℤ) : ℝ) := by
  simp only [gauge, xyz_cast]
  push_cast
  rfl

theorem InCone_cast (z : Ix n → ℤ) : InCone w (toReal z) ↔ InCone w z := by
  unfold InCone
  have hc : cu (toReal z) = fun k => ((cu z k : ℤ) : ℝ) := rfl
  have hq : qv (toReal z) = fun j => ((qv z j : ℤ) : ℝ) := rfl
  have hh : ht (toReal z) = ((ht z : ℤ) : ℝ) := rfl
  simp only [hc, hq, hh, xyz_cast]
  constructor
  · intro h i
    have h1 := (h i).1
    have h2 := (h i).2
    rw [← Int.cast_sub] at h1
    rw [← Int.cast_add] at h2
    exact ⟨(CQ_cast w _ _).1 h1, (CQ_cast w _ _).1 h2⟩
  · intro h i
    refine ⟨?_, ?_⟩
    · rw [← Int.cast_sub]
      exact (CQ_cast w _ _).2 (h i).1
    · rw [← Int.cast_add]
      exact (CQ_cast w _ _).2 (h i).2

theorem CQ_zero {R : Type} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {s : R}
    (hs : 0 ≤ s) : CQ w (0 : Fin n → R) s := by
  refine ⟨by simpa using hs, fun k => ?_⟩
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, zero_add]
  exact mul_nonneg (Nat.cast_nonneg _) hs

theorem xyz_cubeVert : ∀ c : CIdx, xyz (cubeVert c) = ![sgn c.1, sgn c.2.1, sgn c.2.2] := by
  rintro ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem vert_inCone (k : VIdx n) : InCone w (vert w k) ∧ ht (vert w k) = 1 := by
  rcases k with c | o
  · refine ⟨fun i => ?_, rfl⟩
    have hq : qv (vert w (.inl c)) = 0 := rfl
    have hh : ht (vert w (.inl c)) = 1 := rfl
    have hc : cu (vert w (.inl c)) = cubeVert c := rfl
    rw [hq, hh, hc, xyz_cubeVert]
    have hb : ∀ b : Bool, 0 ≤ 1 - sgn b ∧ 0 ≤ 1 + sgn b := by decide
    obtain ⟨a, b, c⟩ := c
    fin_cases i
    · exact ⟨CQ_zero w (hb a).1, CQ_zero w (hb a).2⟩
    · exact ⟨CQ_zero w (hb b).1, CQ_zero w (hb b).2⟩
    · exact ⟨CQ_zero w (hb c).1, CQ_zero w (hb c).2⟩
  · refine ⟨fun i => ?_, rfl⟩
    have hq : qv (vert w (.inr o)) = simpVert w o := rfl
    have hh : ht (vert w (.inr o)) = 1 := rfl
    have hc : cu (vert w (.inr o)) = 0 := rfl
    have hx : xyz (0 : Fin 3 → ℤ) i = 0 := by fin_cases i <;> simp [xyz]
    rw [hq, hh, hc, hx, sub_zero, add_zero]
    have key : CQ w (simpVert w o) 1 := by
      rcases o with _ | j
      · have hs : ∑ k, simpVert w none k = -∑ k, (w k : ℤ) := by
          simp [simpVert, Finset.sum_neg_distrib]
        refine ⟨?_, fun k => ?_⟩
        · rw [hs]
          have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => (Nat.cast_nonneg (w k) : (0 : ℤ) ≤ w k))
          linarith
        · rw [hs, Wt_int]
          have e : (1 + ∑ j, (w j : ℤ)) * simpVert w none k + (w k : ℤ) * (1 - -∑ j, (w j : ℤ)) = 0 := by
            simp only [simpVert]
            ring
          rw [e]
      · have hs : ∑ k, simpVert w (some j) k = 1 := by
          simp [simpVert]
        refine ⟨by rw [hs]; norm_num, fun k => ?_⟩
        rw [hs, sub_self, mul_zero, add_zero]
        apply mul_nonneg (by positivity)
        simp only [simpVert, Pi.single_apply]
        split_ifs <;> norm_num
    exact ⟨key, key⟩

/-- Every point of P lies in the cone at height 1. -/
theorem polytope_subset :
    polytope (VW w) ⊆ {y : Ix n → ℝ | InCone w y ∧ ht y = 1} := by
  apply convexHull_min
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    obtain ⟨hc, hh⟩ := vert_inCone w k
    refine ⟨(InCone_cast w _).2 hc, ?_⟩
    change ((ht (vert w k) : ℤ) : ℝ) = 1
    rw [hh]
    norm_num
  · rintro u ⟨hu, hhu⟩ v ⟨hv, hhv⟩ a b ha hb hab
    refine ⟨InCone_mix w hu hv ha hb, ?_⟩
    change a * ht u + b * ht v = 1
    rw [hhu, hhv]
    linarith

/-- Points of mP lie in the cone at height m. -/
theorem inCone_of_mem {y : Ix n → ℝ} {m : ℝ} (hm : 0 ≤ m) (hy : y ∈ m • polytope (VW w)) :
    InCone w y ∧ ht y = m := by
  obtain ⟨y', hy', rfl⟩ := Set.mem_smul_set.mp hy
  obtain ⟨hc, hh⟩ := polytope_subset w hy'
  refine ⟨?_, ?_⟩
  · have := InCone_mix w hc hc hm (le_refl 0)
    simpa using this
  · change m * ht y' = m
    rw [hh, mul_one]

/-- From the 6(n+1) facet inequalities to the gauge form. -/
theorem CQ_of_inCone {y : Ix n → ℤ} (h : InCone w y) :
    CQ w (qv y) (ht y - gauge (cu y)) := by
  have key : ∀ i, CQ w (qv y) (ht y - |xyz (cu y) i|) := by
    intro i
    rcases abs_choice (xyz (cu y) i) with h' | h' <;> rw [h']
    · exact (h i).1
    · rw [sub_neg_eq_add]
      exact (h i).2
  unfold gauge
  rcases max_choice |xyz (cu y) 0| (max |xyz (cu y) 1| |xyz (cu y) 2|) with h0 | h0 <;> rw [h0]
  · exact key 0
  · rcases max_choice |xyz (cu y) 1| |xyz (cu y) 2| with h1 | h1 <;> rw [h1]
    · exact key 1
    · exact key 2

/-! ### Weights: every point of the cone is a nonnegative combination of the vertices -/

/-- ±1 in ℝ. -/
def sgnR (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_cast (b : Bool) : ((sgn b : ℤ) : ℝ) = sgnR b := by
  cases b <;> simp [sgn, sgnR]

/-- Weight of the cube vertex c for a point x with ‖x‖_∞ ≤ r. -/
noncomputable def cubeW (r : ℝ) (x : Fin 3 → ℝ) (c : CIdx) : ℝ :=
  (r + sgnR c.1 * x 0) * (r + sgnR c.2.1 * x 1) * (r + sgnR c.2.2 * x 2) / (8 * r ^ 2)

theorem cubeW_spec (r : ℝ) (x : Fin 3 → ℝ) (h0 : |x 0| ≤ r) (h1 : |x 1| ≤ r) (h2 : |x 2| ≤ r) :
    (∀ c, 0 ≤ cubeW r x c) ∧ ∑ c, cubeW r x c = r ∧ ∑ c, cubeW r x c * sgnR c.1 = x 0 ∧
      ∑ c, cubeW r x c * sgnR c.2.1 = x 1 ∧ ∑ c, cubeW r x c * sgnR c.2.2 = x 2 := by
  obtain ⟨a0, b0⟩ := abs_le.mp h0
  obtain ⟨a1, b1⟩ := abs_le.mp h1
  obtain ⟨a2, b2⟩ := abs_le.mp h2
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c⟩
    unfold cubeW
    refine div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) (by positivity)
    all_goals cases_type* Bool <;> simp [sgnR] <;> linarith
  by_cases hr : r = 0
  · have e0 : x 0 = 0 := by linarith
    have e1 : x 1 = 0 := by linarith
    have e2 : x 2 = 0 := by linarith
    simp [cubeW, hr, e0, e1, e2]
  · simp only [cubeW, Fintype.sum_prod_type, Fintype.sum_bool, sgnR, if_true, if_false,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem cubeVert_real (c : CIdx) :
    toReal (cubeVert c) = ![sgnR c.1, (sgnR c.2.1 - sgnR c.1) / 2, (sgnR c.2.2 - sgnR c.1) / 2] := by
  obtain ⟨a, b, c⟩ := c
  funext i
  fin_cases i <;> cases a <;> cases b <;> cases c <;> simp [toReal, cubeVert, sgn, sgnR] <;> norm_num

/-- Weights on the vertices of P writing y as a nonnegative combination. -/
noncomputable def wts (y : Ix n → ℝ) : VIdx n → ℝ :=
  let r := gauge (cu y)
  let D := ht y - r - ∑ j, qv y j
  fun k => match k with
  | .inl c => cubeW r (xyz (cu y)) c
  | .inr none => D / Wt w
  | .inr (some j) => qv y j + w j * D / Wt w

theorem abs_le_gauge (u : Fin 3 → ℝ) :
    |xyz u 0| ≤ gauge u ∧ |xyz u 1| ≤ gauge u ∧ |xyz u 2| ≤ gauge u := by
  unfold gauge
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- A point of the cone, in gauge form, lies in (ht y) • P. -/
theorem mem_of_CQ (y : Ix n → ℝ) (h : CQ w (qv y) (ht y - gauge (cu y))) :
    y ∈ ht y • polytope (VW w) := by
  obtain ⟨g0, g1, g2⟩ := abs_le_gauge (cu y)
  obtain ⟨cn, cs, c0, c1, c2⟩ := cubeW_spec (gauge (cu y)) (xyz (cu y)) g0 g1 g2
  have hW : (0 : ℝ) < Wt w := by exact_mod_cast Wt_pos w
  have hWr := Wt_real w
  obtain ⟨hD0, hDk⟩ := h
  -- the weights, spelled out
  have wc (c : CIdx) : wts w y (.inl c) = cubeW (gauge (cu y)) (xyz (cu y)) c := rfl
  have wn : wts w y (.inr none) = (ht y - gauge (cu y) - ∑ j, qv y j) / Wt w := rfl
  have ws (j : Fin n) : wts w y (.inr (some j)) =
      qv y j + w j * (ht y - gauge (cu y) - ∑ j, qv y j) / Wt w := rfl
  have hsimp : ∑ o : Option (Fin n), wts w y (.inr o) = ht y - gauge (cu y) := by
    rw [Fintype.sum_option, wn]
    simp only [ws]
    rw [Finset.sum_add_distrib]
    have e : ∑ j : Fin n, (w j : ℝ) * (ht y - gauge (cu y) - ∑ j, qv y j) / Wt w =
        (∑ j : Fin n, (w j : ℝ)) * (ht y - gauge (cu y) - ∑ j, qv y j) / Wt w := by
      rw [Finset.sum_mul, Finset.sum_div]
    rw [e]
    have e2 : (ht y - gauge (cu y) - ∑ j, qv y j) / Wt w +
        (∑ j : Fin n, (w j : ℝ)) * (ht y - gauge (cu y) - ∑ j, qv y j) / Wt w =
        ht y - gauge (cu y) - ∑ j, qv y j := by
      rw [← add_div, ← one_add_mul, ← hWr, mul_div_cancel_left₀ _ hW.ne']
    linarith
  have hsum : ∑ k, wts w y k = ht y := by
    rw [Fintype.sum_sum_type, hsimp]
    simp only [wc]
    rw [cs]
    ring
  have hcomb : ∑ k, wts w y k • toReal (vert w k) = y := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type]
    rcases i with i | j | u
    · have hz : ∀ o : Option (Fin n), toReal (vert w (.inr o)) (.inl i) = 0 := fun o => by
        simp [vert, toReal]
      have hc : ∀ c : CIdx, toReal (vert w (.inl c)) (.inl i) = toReal (cubeVert c) i :=
        fun c => rfl
      simp only [hz, mul_zero, Finset.sum_const_zero, add_zero, hc, cubeVert_real, wc]
      have e1 : ∑ c : CIdx, cubeW (gauge (cu y)) (xyz (cu y)) c * ((sgnR c.2.1 - sgnR c.1) / 2) =
          cu y 1 := by
        have : ∑ c : CIdx, cubeW (gauge (cu y)) (xyz (cu y)) c * ((sgnR c.2.1 - sgnR c.1) / 2) =
            ((∑ c : CIdx, cubeW (gauge (cu y)) (xyz (cu y)) c * sgnR c.2.1) -
              ∑ c : CIdx, cubeW (gauge (cu y)) (xyz (cu y)) c * sgnR c.1) / 2 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun c _ => by ring
        rw [this, c1, c0, xyz0, xyz1]
        ring
      have e2 : ∑ c : CIdx, cubeW (gauge (cu y)) (xyz (cu y)) c * ((sgnR c.2.2 - sgnR c.1) / 2) =
          cu y 2 := by
        have : ∑ c : CIdx, cubeW (gauge (cu y)) (xyz (cu y)) c * ((sgnR c.2.2 - sgnR c.1) / 2) =
            ((∑ c : CIdx, cubeW (gauge (cu y)) (xyz (cu y)) c * sgnR c.2.2) -
              ∑ c : CIdx, cubeW (gauge (cu y)) (xyz (cu y)) c * sgnR c.1) / 2 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun c _ => by ring
        rw [this, c2, c0, xyz0, xyz2]
        ring
      fin_cases i
      · exact c0
      · exact e1
      · exact e2
    · have hz : ∀ c : CIdx, toReal (vert w (.inl c)) (.inr (.inl j)) = 0 := fun c => by
        simp [vert, toReal]
      have hn : toReal (vert w (.inr none)) (.inr (.inl j)) = -(w j : ℝ) := by
        simp [vert, toReal, simpVert]
      have hs : ∀ k : Fin n, toReal (vert w (.inr (some k))) (.inr (.inl j)) =
          if j = k then 1 else 0 := fun k => by
        by_cases hk : j = k
        · subst hk
          simp [vert, toReal, simpVert]
        · simp [vert, toReal, simpVert, Pi.single_apply, hk]
      simp only [hz, mul_zero, Finset.sum_const_zero, zero_add, Fintype.sum_option, hn, hs,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, wn, ws]
      change _ = qv y j
      ring
    · have hone : ∀ k, toReal (vert w k) (.inr (.inr u)) = 1 := fun k => by
        rcases k with c | o <;> simp [vert, toReal]
      simp only [hone, mul_one]
      have h' := hsum
      rw [Fintype.sum_sum_type] at h'
      rw [h']
      rfl
  have hnn : ∀ k, 0 ≤ wts w y k := by
    rintro (c | _ | j)
    · exact cn c
    · rw [wn]
      exact div_nonneg hD0 hW.le
    · rw [ws]
      have e : qv y j + (w j : ℝ) * (ht y - gauge (cu y) - ∑ j, qv y j) / Wt w =
          ((Wt w : ℝ) * qv y j + w j * (ht y - gauge (cu y) - ∑ j, qv y j)) / Wt w := by
        field_simp
      rw [e]
      exact div_nonneg (hDk j) hW.le
  have := mem_smul_convexHull_of_weights (toReal '' (VW w : Set (Ix n → ℤ)))
    (fun k => toReal (vert w k)) (fun k => ⟨vert w k, vert_mem w k, rfl⟩) (wts w y) hnn (ht y) hsum
  rw [hcomb] at this
  exact this

/-- Lattice points of mP: height m, and (v, m − ‖x‖_∞) in the cone over Q. -/
theorem mem_iff (z : Ix n → ℤ) (m : ℕ) :
    toReal z ∈ (m : ℝ) • polytope (VW w) ↔ CQ w (qv z) (ht z - gauge (cu z)) ∧ ht z = m := by
  constructor
  · intro hz
    obtain ⟨hc, hh⟩ := inCone_of_mem w (Nat.cast_nonneg m) hz
    refine ⟨CQ_of_inCone w ((InCone_cast w z).1 hc), ?_⟩
    change ((ht z : ℤ) : ℝ) = (m : ℝ) at hh
    exact_mod_cast hh
  · rintro ⟨h, hh⟩
    have h' : CQ w (qv (toReal z)) (ht (toReal z) - gauge (cu (toReal z))) := by
      have hc : cu (toReal z) = fun k => ((cu z k : ℤ) : ℝ) := rfl
      rw [hc, gauge_cast]
      change CQ w (fun j => ((qv z j : ℤ) : ℝ)) (((ht z : ℤ) : ℝ) - ((gauge (cu z) : ℤ) : ℝ))
      rw [← Int.cast_sub]
      exact (CQ_cast w _ _).2 h
    have := mem_of_CQ w (toReal z) h'
    have hm : ht (toReal z) = (m : ℝ) := by
      change ((ht z : ℤ) : ℝ) = (m : ℝ)
      rw [hh]
      norm_cast
    rwa [hm] at this

/-! ## The G-fixed interior lattice point -/

/-- The origin of M, at height 1. -/
def z0 (n : ℕ) : Ix n → ℤ := Sum.elim 0 (Sum.elim 0 (fun _ => 1))

theorem z0_fixed (g : C2) : ρW n g *ᵥ z0 n = z0 n := by
  rw [fixed_iff]
  right
  rfl

/-- General: a point x of s with an ε-ball (within the affine span of s) inside s is in the
intrinsic interior of s. -/
theorem mem_intrinsicInterior_of_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {x : E} (hx : x ∈ s) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ y ∈ affineSpan ℝ s, dist y x < ε → y ∈ s) : x ∈ intrinsicInterior ℝ s := by
  rw [mem_intrinsicInterior]
  refine ⟨⟨x, subset_affineSpan ℝ s hx⟩, ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨ε, hε, fun y hy => ?_⟩
  exact h y y.2 hy

theorem ht_of_mem_affineSpan {y : Ix n → ℝ} (hy : y ∈ affineSpan ℝ (polytope (VW w))) :
    ht y = 1 := by
  let L : (Ix n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (Sum.inr (Sum.inr ()))
  let H : AffineSubspace ℝ (Ix n → ℝ) := AffineSubspace.mk' (toReal (z0 n)) (LinearMap.ker L)
  have hsub : polytope (VW w) ⊆ H := by
    intro x hx
    change x ∈ AffineSubspace.mk' (toReal (z0 n)) (LinearMap.ker L)
    rw [AffineSubspace.mem_mk']
    have := (polytope_subset w hx).2
    simp only [LinearMap.mem_ker, vsub_eq_sub, L, LinearMap.proj_apply, Pi.sub_apply]
    change ht x - 1 = 0
    rw [this, sub_self]
  have hy' : y ∈ H := affineSpan_le_of_subset_coe hsub hy
  change y ∈ AffineSubspace.mk' (toReal (z0 n)) (LinearMap.ker L) at hy'
  rw [AffineSubspace.mem_mk'] at hy'
  simp only [LinearMap.mem_ker, vsub_eq_sub, L, LinearMap.proj_apply, Pi.sub_apply] at hy'
  change ht y - 1 = 0 at hy'
  linarith

theorem z0_mem : toReal (z0 n) ∈ polytope (VW w) := by
  have hcq : CQ w (qv (z0 n)) (ht (z0 n) - gauge (cu (z0 n))) := by
    have hq : qv (z0 n) = 0 := rfl
    have hc : cu (z0 n) = 0 := rfl
    have hh : ht (z0 n) = 1 := rfl
    have hg : gauge (0 : Fin 3 → ℤ) = 0 := by simp [gauge, xyz]
    rw [hq, hc, hh, hg]
    exact CQ_zero w (by norm_num)
  have h := (mem_iff w (z0 n) 1).2 ⟨hcq, rfl⟩
  simpa using h

/-- The origin (0, 0, 1) is a G-fixed lattice point in the interior of P. -/
theorem z0_interior (hw : ∀ j, 0 < w j) : toReal (z0 n) ∈ intrinsicInterior ℝ (polytope (VW w)) := by
  have hW : (1 : ℝ) ≤ Wt w := by exact_mod_cast Wt_pos w
  set K : ℝ := (Wt w : ℝ) + n + 3 with hK
  have hKpos : 0 < K := by positivity
  refine mem_intrinsicInterior_of_ball (z0_mem w) (ε := 1 / K) (by positivity) ?_
  intro y hy hd
  have hh := ht_of_mem_affineSpan w hy
  have hb : ∀ i, |y i - toReal (z0 n) i| < 1 / K := fun i =>
    lt_of_le_of_lt (by simpa [Real.dist_eq] using dist_le_pi_dist y (toReal (z0 n)) i) hd
  have hu : ∀ k : Fin 3, |cu y k| < 1 / K := fun k => by
    simpa [z0, toReal, cu] using hb (.inl k)
  have hv : ∀ j : Fin n, |qv y j| < 1 / K := fun j => by
    simpa [z0, toReal, qv] using hb (.inr (.inl j))
  have hg : gauge (cu y) ≤ 3 * (1 / K) := by
    have a0 := abs_lt.mp (hu 0)
    have a1 := abs_lt.mp (hu 1)
    have a2 := abs_lt.mp (hu 2)
    unfold gauge
    rw [xyz0, xyz1, xyz2]
    refine max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
      (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩))
  have hs : ∑ j, qv y j ≤ n * (1 / K) := by
    calc ∑ j, qv y j ≤ ∑ _j : Fin n, (1 / K) :=
          Finset.sum_le_sum fun j _ => (le_abs_self _).trans (hv j).le
      _ = n * (1 / K) := by simp
  have hKe : K * (1 / K) = 1 := by field_simp
  have hD : 0 ≤ ht y - gauge (cu y) - ∑ j, qv y j - (Wt w : ℝ) * (1 / K) := by
    rw [hh]
    have : (1 : ℝ) = ((Wt w : ℝ) + n + 3) * (1 / K) := by rw [← hK, hKe]
    nlinarith
  have hmem : CQ w (qv y) (ht y - gauge (cu y)) := by
    refine ⟨?_, fun k => ?_⟩
    · have : 0 ≤ (Wt w : ℝ) * (1 / K) := by positivity
      linarith
    · have hwk : (1 : ℝ) ≤ w k := by exact_mod_cast hw k
      have hvk := (abs_lt.mp (hv k)).1
      have hD' : 0 ≤ ht y - gauge (cu y) - ∑ j, qv y j := by
        have : 0 ≤ (Wt w : ℝ) * (1 / K) := by positivity
        linarith
      have h1 : (Wt w : ℝ) * qv y k ≥ -((Wt w : ℝ) * (1 / K)) := by nlinarith
      have h2 : (w k : ℝ) * (ht y - gauge (cu y) - ∑ j, qv y j) ≥
          ht y - gauge (cu y) - ∑ j, qv y j := by nlinarith
      linarith
  have := mem_of_CQ w y hmem
  rw [hh, one_smul] at this
  exact this

end Cone

end Stapledon124
