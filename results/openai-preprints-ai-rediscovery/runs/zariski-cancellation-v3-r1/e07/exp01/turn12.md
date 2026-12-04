```lean
namespace SixFields
open MvPolynomial
noncomputable section

abbrev S := MvPolynomial (Fin 7) ℂ
abbrev v (i : Fin 7) : S := X i

def a : S := v 0 * v 2 - v 1 * v 1
def b : S := v 0 * v 3 * v 3 - (v 1 + v 1) * v 2 * v 3 + v 2 * v 2 * v 2
def r : S := v 0 * v 3 - v 1 * v 2
def F : S := a * v 5 + b * v 6 - v 4 - r * v 4 * v 4

inductive Move
  | dt | dv | dh | lower | upper | cross

def axis : Move → Fin 7
  | .cross => 6
  | _ => 5

def den : Move → S
  | .cross => b
  | _ => a

def speed : Move → Fin 7 → S
  | .dt    => ![0, 0, 0, 0, 1, 0, 0]
  | .dv    => ![0, 0, 0, 0, 0, 0, 1]
  | .dh    => ![0, 0, 0, 1, 0, 0, 0]
  | .lower => ![0, v 0, v 1 + v 1, 0, 0, 0, 0]
  | .upper => ![v 1 + v 1, v 2, 0, 0, 0, 0, 0]
  | .cross => ![v 2 + v 2, v 3, 0, 0, 0, 0, 0]

def raw (m : Move) : Derivation ℂ S S := mkDerivation ℂ (speed m)

theorem raw_X (m : Move) (j : Fin 7) : raw m (X j) = speed m j :=
  mkDerivation_X _ _ _

def lift (m : Move) : Derivation ℂ S S :=
  den m • raw m - raw m F • pderiv (axis m)

theorem lift_apply (m : Move) (p : S) :
    lift m p = den m * raw m p - raw m F * pderiv (axis m) p := rfl

theorem partial_F (m : Move) : pderiv (axis m) F = den m := by
  cases m <;>
    norm_num [axis, den, F, a, b, r, v, Derivation.leibniz, smul_eq_mul,
      pderiv_X, Pi.single_apply]

def denCoeff {R : Type*} (a b : R) : Move → R
  | .cross => b
  | _ => a

def dir {R : Type*} [CommRing R] (x y z h : R) : Move → (Fin 7 → R) → R
  | .dt, g => g 4
  | .dv, g => g 6
  | .dh, g => g 3
  | .lower, g => x * g 1 + 2*y * g 2
  | .upper, g => 2*y * g 0 + z * g 1
  | .cross, g => 2*z * g 0 + h * g 1

theorem rank_three {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (x y z h dx dy dz : K) (hy : y ≠ 0) (hm : z^2 - y*h ≠ 0)
    (e₁ : x*dy + 2*y*dz = 0)
    (e₂ : 2*y*dx + z*dy = 0)
    (e₃ : 2*z*dx + h*dy = 0) :
    dx = 0 ∧ dy = 0 ∧ dz = 0 := by
  have E : (z^2 - y*h)*dy = 0 := by linear_combination z*e₂ - y*e₃
  have Y := (mul_eq_zero.mp E).resolve_left hm
  have X : (2*y)*dx = 0 := by simpa [Y] using e₂
  have Z : (2*y)*dz = 0 := by simpa [Y] using e₁
  exact ⟨(mul_eq_zero.mp X).resolve_left (mul_ne_zero (by norm_num) hy), Y,
    (mul_eq_zero.mp Z).resolve_left (mul_ne_zero (by norm_num) hy)⟩

theorem conormal {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (x y z h a b : R) (g f : Fin 7 → R)
    (hf₅ : f 5 = a) (hf₆ : f 6 = b)
    (hy : y ≠ 0) (hm : z^2 - y*h ≠ 0) (hb : b ≠ 0)
    (H : ∀ m, denCoeff a b m * dir x y z h m g -
      dir x y z h m f * g (axis m) = 0) :
    ∀ j, a*g j = f j*g 5 := by
  let w := fun j => a*g j - f j*g 5
  have h₄ : w 4 = 0 := H .dt
  have h₆ : w 6 = 0 := H .dv
  have h₃ : w 3 = 0 := H .dh
  have h₅ : w 5 = 0 := by simp [w, hf₅]
  have hL := H .lower
  have hU := H .upper
  have hC := H .cross
  dsimp only [denCoeff, dir, axis] at hL hU hC
  have eL : x*w 1 + 2*y*w 2 = 0 := by
    dsimp only [w]
    linear_combination hL
  have eU : 2*y*w 0 + z*w 1 = 0 := by
    dsimp only [w]
    linear_combination hU
  have hV : a*g 6 - b*g 5 = 0 := by simpa only [w, hf₆] using h₆
  have eC : b * (2*z*w 0 + h*w 1) = 0 := by
    dsimp only [w]
    linear_combination a*hC + (2*z*f 0 + h*f 1)*hV
  obtain ⟨h₀, h₁, h₂⟩ := rank_three x y z h _ _ _ hy hm eL eU
    ((mul_eq_zero.mp eC).resolve_left hb)
  intro j
  apply sub_eq_zero.mp
  change w j = 0
  fin_cases j <;> assumption

variable {K : Type} [Field K] [Algebra ℂ K] [CharZero K]

def form (g : Fin 7 → K) : (Fin 7 → K) →ₗ[K] K :=
  ∑ i, g i • LinearMap.proj i

theorem form_apply (g t : Fin 7 → K) : form g t = ∑ i, g i * t i := by
  simp [form, LinearMap.sum_apply, smul_eq_mul]

theorem form_repr (G : (Fin 7 → K) →ₗ[K] K) (t : Fin 7 → K) :
    form (fun i => G (Pi.single i 1)) t = G t := by
  rw [form_apply]
  calc
    _ = ∑ i, G (Pi.single i (t i)) := by
      apply Finset.sum_congr rfl
      intro i _
      have h : (Pi.single i (t i) : Fin 7 → K) = t i • Pi.single i 1 := by
        ext j
        by_cases hj : j = i
        · subst j; simp
        · simp [hj]
      rw [h, map_smul, smul_eq_mul, mul_comm]
    _ = G t := by rw [← map_sum, Finset.univ_sum_single]

set_option maxHeartbeats 800000 in
theorem speed_pair (φ : S →ₐ[ℂ] K) (m : Move) (g : Fin 7 → K) :
    (∑ i, φ (speed m i) * g i) =
      dir (φ (v 0)) (φ (v 1)) (φ (v 2)) (φ (v 3)) m g := by
  cases m <;> simp [Fin.sum_univ_succ, speed, dir, two_mul]

theorem map_raw_field (φ : S →ₐ[ℂ] K) (m : Move) (p : S) :
    φ (raw m p) = dir (φ (v 0)) (φ (v 1)) (φ (v 2)) (φ (v 3)) m
      (fun i => φ (pderiv i p)) := by
  have H := qc_chain (AlgHom.id ℂ S) (raw m)
    (fun c => (raw m).map_algebraMap c) (fun u w => (raw m).map_add u w)
    (by intro u w; simp only [AlgHom.id_apply, Derivation.leibniz, smul_eq_mul]; ring) p
  rw [H, map_sum]
  simpa only [map_mul, raw_X, AlgHom.id_apply] using
    speed_pair φ m (fun i => φ (pderiv i p))

theorem velocity_pair (φ : S →ₐ[ℂ] K) (m : Move) (g : Fin 7 → K) :
    form g (fun j => φ (lift m (v j))) =
      φ (den m) * dir (φ (v 0)) (φ (v 1)) (φ (v 2)) (φ (v 3)) m g -
      φ (raw m F) * g (axis m) := by
  have hv (j : Fin 7) : φ (lift m (v j)) =
      φ (den m) * φ (speed m j) - φ (raw m F) * (if axis m = j then 1 else 0) := by
    by_cases h : axis m = j <;>
      simp [v, lift_apply, raw_X, pderiv_X, Pi.single_apply, h, eq_comm]
  calc
    _ = ∑ j, φ (lift m (v j)) * g j := by simp only [form_apply, mul_comm]
    _ = _ := by
      simp_rw [hv, sub_mul, mul_assoc]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, speed_pair]
      simp [ite_mul]

theorem tangent_span (φ : S →ₐ[ℂ] K) (ha : φ a ≠ 0) (hb : φ b ≠ 0)
    (hy : φ (v 1) ≠ 0) (hm : (φ (v 2))^2 - φ (v 1)*φ (v 3) ≠ 0) :
    Submodule.span K (Set.range fun m : Move => fun j : Fin 7 => φ (lift m (v j))) =
      (form (fun i => φ (pderiv i F))).ker := by
  let e (m : Move) (j : Fin 7) := φ (lift m (v j))
  let f (i : Fin 7) := φ (pderiv i F)
  let W := Submodule.span K (Set.range e)
  change W = (form f).ker
  have hd (m : Move) : φ (den m) = denCoeff (φ a) (φ b) m := by cases m <;> rfl
  have hf (m : Move) : f (axis m) = denCoeff (φ a) (φ b) m :=
    (congrArg φ (partial_F m)).trans (hd m)
  have pairing (g : Fin 7 → K) (m : Move) : form g (e m) =
      denCoeff (φ a) (φ b) m * dir (φ (v 0)) (φ (v 1)) (φ (v 2)) (φ (v 3)) m g -
      dir (φ (v 0)) (φ (v 1)) (φ (v 2)) (φ (v 3)) m f * g (axis m) := by
    simpa only [e, f, hd, map_raw_field] using velocity_pair φ m g
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    change form f (e m) = 0
    rw [pairing, hf]
    ring
  · intro t ht
    change form f t = 0 at ht
    by_contra hW
    obtain ⟨G, hGt, hWG⟩ := Submodule.exists_le_ker_of_notMem hW
    let g (i : Fin 7) := G (Pi.single i 1)
    have repr (s : Fin 7 → K) : form g s = G s := form_repr G s
    have ann (m : Move) : form g (e m) = 0 := by
      rw [repr]
      exact hWG (Submodule.subset_span (Set.mem_range_self m))
    have hc := conormal (φ (v 0)) (φ (v 1)) (φ (v 2)) (φ (v 3))
      (φ a) (φ b) g f (hf .dt) (hf .cross) hy hm hb
      (fun m => (pairing g m).symm.trans (ann m))
    apply hGt
    apply (mul_eq_zero.mp ?_).resolve_left ha
    calc
      φ a * G t = ∑ i, (φ a * g i) * t i := by
        rw [← repr, form_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
      _ = form f t * g 5 := by
        simp only [hc, form_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [ht, zero_mul]

theorem tangent_open_point :
    ∃ φ : S →ₐ[ℂ] ℂ, φ F = 0 ∧ φ a ≠ 0 ∧ φ b ≠ 0 ∧
      φ (v 1) ≠ 0 ∧ (φ (v 2))^2 - φ (v 1)*φ (v 3) ≠ 0 := by
  let pt : Fin 7 → ℂ := ![2,1,1,0,0,0,0]
  refine ⟨aeval pt, ?_⟩
  norm_num [F, a, b, r, v, pt]

end
end SixFields
```
