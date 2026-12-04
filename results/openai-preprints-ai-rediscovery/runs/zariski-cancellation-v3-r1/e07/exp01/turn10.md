```lean
namespace SixFields
open MvPolynomial
noncomputable section

abbrev S := MvPolynomial (Fin 7) ℂ
abbrev v (i : Fin 7) : S := X i

inductive Move
  | dt | dv | dh | lower | upper | cross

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

def dir {R : Type*} [CommRing R] (x y z h : R) : Move → (Fin 7 → R) → R
  | .dt, g => g 4
  | .dv, g => g 6
  | .dh, g => g 3
  | .lower, g => x * g 1 + 2*y * g 2
  | .upper, g => 2*y * g 0 + z * g 1
  | .cross, g => 2*z * g 0 + h * g 1

set_option maxHeartbeats 800000 in
theorem map_raw (φ : S →ₐ[ℂ] S) (m : Move) (p : S) :
    φ (raw m p) = dir (φ (v 0)) (φ (v 1)) (φ (v 2)) (φ (v 3)) m
      (fun i => φ (pderiv i p)) := by
  have H := qc_chain (AlgHom.id ℂ S) (raw m)
    (fun c => (raw m).map_algebraMap c) (fun u w => (raw m).map_add u w)
    (by intro u w; simp only [AlgHom.id_apply, Derivation.leibniz, smul_eq_mul]; ring) p
  rw [H, map_sum]
  simp only [raw_X, AlgHom.id_apply, map_mul]
  cases m <;> simp [Fin.sum_univ_succ, dir, speed, two_mul] <;> ring

theorem constant_of_partials {ι : Type} (p : MvPolynomial ι ℂ)
    (hp : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  ext d
  by_cases hd : d = 0
  · simp [hd]
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    exact hd (Finsupp.ext h)
  let m := d - Finsupp.single i 1
  have hm : m + Finsupp.single i 1 = d :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have he : p.coeff d * ((m i : ℂ) + 1) = 0 := calc
    _ = (0 : MvPolynomial ι ℂ).coeff m := by
      simpa only [coeff_pderiv, hm] using
        congrArg (fun q : MvPolynomial ι ℂ => q.coeff m) (hp i)
    _ = 0 := rfl
  have hn : (m i : ℂ) + 1 ≠ 0 := by exact_mod_cast (show m i + 1 ≠ 0 by omega)
  have hz := (mul_eq_zero.mp he).resolve_right hn
  simp [hz, coeff_C, Ne.symm hd]

theorem pull_constant (φ : S →ₐ[ℂ] S) (F p a : S) (k : Fin 7)
    (hF : φ F = 0) (ha : a ≠ 0)
    (H : ∀ j, a * φ (pderiv j p) = φ (pderiv j F) * φ (pderiv k p)) :
    φ p = C ((φ p).coeff 0) := by
  apply constant_of_partials
  intro j
  have chain (q : S) : pderiv j (φ q) =
      ∑ i, pderiv j (φ (X i)) * φ (pderiv i q) :=
    qc_chain φ (fun w => pderiv j (φ w))
      (by intro c; rw [show φ (C c) = C c from φ.commutes c, pderiv_C])
      (by intro u w; simp)
      (by intro u w; simp only [map_mul, Derivation.leibniz, smul_eq_mul]; ring) q
  apply (mul_eq_zero.mp ?_).resolve_left ha
  calc
    a * pderiv j (φ p) =
        ∑ i, pderiv j (φ (X i)) * (a * φ (pderiv i p)) := by
      rw [chain p, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, pderiv j (φ (X i)) * (φ (pderiv i F) * φ (pderiv k p)) := by
      simp only [H]
    _ = pderiv j (φ F) * φ (pderiv k p) := by
      rw [chain F, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hF, map_zero, zero_mul]

end
end SixFields
```
