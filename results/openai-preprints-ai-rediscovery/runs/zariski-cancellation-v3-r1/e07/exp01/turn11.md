```lean
namespace SixLND

variable {B Q : Type} [CommRing B] [Algebra ℂ B] [CommRing Q] [Algebra ℂ Q]

def jet (D : Derivation ℂ B B) (k : ℕ) : B →ₗ[ℂ] B := D.toLinearMap ^ k

theorem jet_step (D : Derivation ℂ B B) (k : ℕ) (p : B) :
    jet D (k+1) p = jet D k (D p) := by
  unfold jet
  rw [pow_succ]
  rfl

theorem jet_pad (D : Derivation ℂ B B) {k : ℕ} {p : B}
    (h : jet D k p = 0) (m : ℕ) : jet D (m+k) p = 0 := by
  change (D.toLinearMap ^ (m+k)) p = 0
  rw [pow_add]
  change jet D m (jet D k p) = 0
  rw [h, map_zero]

theorem jet_mul_zero (D : Derivation ℂ B B) (m n : ℕ) (p q : B)
    (hp : jet D m p = 0) (hq : jet D n q = 0) :
    jet D (m+n) (p*q) = 0 := by
  induction m generalizing n p q with
  | zero =>
    change p = 0 at hp
    simp [hp]
  | succ m ih =>
    induction n generalizing p q with
    | zero =>
      change q = 0 at hq
      simp [hq]
    | succ n jh =>
      have hp' : jet D m (D p) = 0 := (jet_step D m p).symm.trans hp
      have hq' : jet D n (D q) = 0 := (jet_step D n q).symm.trans hq
      have e₁ := ih (n+1) (D p) q hp' hq
      have e₂ := jh p (D q) hp hq'
      rw [show (m+1)+(n+1) = ((m+1)+n)+1 by omega, jet_step,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, e₂,
        mul_comm q (D p), show (m+1)+n = m+(n+1) by omega, e₁, add_zero]

def dies (D : Derivation ℂ B B) (p : B) : Prop := ∃ k, jet D k p = 0

def nilAlg (D : Derivation ℂ B B) : Subalgebra ℂ B where
  carrier := {p | dies D p}
  add_mem' := by
    rintro p q ⟨k, hk⟩ ⟨m, hm⟩
    refine ⟨m+k, ?_⟩
    rw [map_add, jet_pad D hk m, Nat.add_comm m k, jet_pad D hm k, add_zero]
  mul_mem' := by
    rintro p q ⟨k, hk⟩ ⟨m, hm⟩
    exact ⟨k+m, jet_mul_zero D k m p q hk hm⟩
  algebraMap_mem' := by
    intro c
    refine ⟨1, ?_⟩
    change (D.toLinearMap ^ 1) _ = 0
    rw [pow_one]
    exact D.map_algebraMap c

theorem nil_pre (D : Derivation ℂ B B) {p : B} (hp : D p ∈ nilAlg D) :
    p ∈ nilAlg D := by
  obtain ⟨k, hk⟩ := hp
  exact ⟨k+1, (jet_step D k p).trans hk⟩

theorem nil_fixed (D : Derivation ℂ B B) {p : B} (hp : D p = 0) :
    p ∈ nilAlg D := nil_pre D (hp ▸ (nilAlg D).zero_mem)

theorem nil_transfer (D d : Derivation ℂ B B) (k : B) (hk : D k = 0)
    (free : B → Prop) (hs : ∀ p, free p → free (d p))
    (hl : ∀ p, free p → D p = k * d p) (p : B) (hp : free p) (hn : dies d p) :
    p ∈ nilAlg D := by
  obtain ⟨m, hm⟩ := hn
  induction m generalizing p with
  | zero =>
    change p = 0 at hm
    simp [hm]
  | succ m ih =>
    apply nil_pre
    rw [hl p hp]
    exact (nilAlg D).mul_mem (nil_fixed D hk)
      (ih (d p) (hs p hp) ((jet_step d m p).symm.trans hm))

open MvPolynomial

theorem nil_all {ι : Type} (D : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ))
    (hX : ∀ i, X i ∈ nilAlg D) (p : MvPolynomial ι ℂ) : dies D p := by
  change p ∈ nilAlg D
  induction p using MvPolynomial.induction_on with
  | C c => exact (nilAlg D).algebraMap_mem c
  | add p q hp hq => exact (nilAlg D).add_mem hp hq
  | mul_X p i hp => exact (nilAlg D).mul_mem hp (hX i)

theorem descend (π : B →ₐ[ℂ] Q) (hπ : Function.Surjective π)
    (D : Derivation ℂ B B) (hker : ∀ p, π p = 0 → π (D p) = 0)
    (hnil : ∀ p, dies D p) :
    ∃ E : Derivation ℂ Q Q, (∀ p, E (π p) = π (D p)) ∧ ∀ q, dies E q := by
  classical
  let f := fun q => π (D ((hπ q).choose))
  have hf (p : B) : f (π p) = π (D p) := by
    have H := hker ((hπ (π p)).choose - p) (by rw [map_sub, (hπ (π p)).choose_spec, sub_self])
    simpa [f, map_sub, sub_eq_zero] using H
  let L : Q →ₗ[ℂ] Q :=
    { toFun := f
      map_add' := by
        intro q r
        obtain ⟨p, rfl⟩ := hπ q
        obtain ⟨s, rfl⟩ := hπ r
        rw [← map_add, hf, map_add, map_add, hf, hf]
      map_smul' := by
        intro c q
        obtain ⟨p, rfl⟩ := hπ q
        rw [← map_smul, hf, D.map_smul, map_smul, hf]
        rfl }
  let E : Derivation ℂ Q Q := Derivation.mk' L (by
    intro q r
    obtain ⟨p, rfl⟩ := hπ q
    obtain ⟨s, rfl⟩ := hπ r
    change f (π p * π s) = π p • f (π s) + π s • f (π p)
    rw [← map_mul, hf, Derivation.leibniz, hf, hf, map_add]
    simp [smul_eq_mul])
  refine ⟨E, hf, ?_⟩
  intro q
  obtain ⟨p, rfl⟩ := hπ q
  have he (k : ℕ) (v : B) : jet E k (π v) = π (jet D k v) := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [jet_step, jet_step, show E (π v) = π (D v) from hf v, ih]
  obtain ⟨k, hk⟩ := hnil p
  exact ⟨k, by rw [he, hk, map_zero]⟩

theorem descend_principal (F : B) (D : Derivation ℂ B B)
    (hF : D F = 0) (hnil : ∀ p, dies D p) :
    let I : Ideal B := Ideal.span {F}
    let π := Ideal.Quotient.mkₐ ℂ I
    ∃ E : Derivation ℂ (B ⧸ I) (B ⧸ I),
      (∀ p, E (π p) = π (D p)) ∧ ∀ q, dies E q := by
  let I : Ideal B := Ideal.span {F}
  let π := Ideal.Quotient.mkₐ ℂ I
  apply descend π Ideal.Quotient.mk_surjective D _ hnil
  intro p hp
  have hm : p ∈ Ideal.span {F} := Ideal.Quotient.eq_zero_iff_mem.mp hp
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hm
  have hz : π F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton F))
  simp [Derivation.leibniz, smul_eq_mul, hF, hz]

end SixLND

namespace SixFields
open MvPolynomial SixLND
noncomputable section

abbrev S := MvPolynomial (Fin 7) ℂ
abbrev v (i : Fin 7) : S := X i

def a : S := v 0 * v 2 - v 1 * v 1
def b : S := v 0 * v 3 * v 3 - (v 1 + v 1) * v 2 * v 3 + v 2 * v 2 * v 2
def r : S := v 0 * v 3 - v 1 * v 2
def F : S := a * v 5 + b * v 6 - v 4 - r * v 4 * v 4
abbrev I : Ideal S := Ideal.span {F}
abbrev A := S ⧸ I
abbrev π : S →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I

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

theorem raw_den (m : Move) : raw m (den m) = 0 := by
  cases m <;>
    simp [den, a, b, v, Derivation.leibniz, smul_eq_mul, raw_X, speed] <;> ring

theorem partial_den (m : Move) : pderiv (axis m) (den m) = 0 := by
  cases m <;>
    norm_num [axis, den, a, b, v, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply]

theorem partial_F (m : Move) : pderiv (axis m) F = den m := by
  cases m <;>
    norm_num [axis, den, F, a, b, r, v, Derivation.leibniz, smul_eq_mul,
      pderiv_X, Pi.single_apply]

theorem speed_free (m : Move) (j : Fin 7) : pderiv (axis m) (speed m j) = 0 := by
  cases m <;> fin_cases j <;> norm_num [axis, speed, v, pderiv_X, Pi.single_apply]

theorem raw_axis (m : Move) : raw m (X (axis m)) = 0 := by
  rw [raw_X]
  cases m <;> rfl

theorem partial_raw (m : Move) (p : S) :
    pderiv (axis m) (raw m p) = raw m (pderiv (axis m) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc (D : Derivation ℂ S S) : D (C c) = 0 := D.map_algebraMap c
    simp only [hc, map_zero]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    have hj : pderiv (axis m) (raw m (X j)) = raw m (pderiv (axis m) (X j)) := by
      rw [raw_X, speed_free, pderiv_X]
      by_cases he : j = axis m <;> simp [he]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hp, hj]
    ring

def lift (m : Move) : Derivation ℂ S S :=
  den m • raw m - raw m F • pderiv (axis m)

theorem lift_apply (m : Move) (p : S) :
    lift m p = den m * raw m p - raw m F * pderiv (axis m) p := rfl

theorem lift_F (m : Move) : lift m F = 0 := by
  rw [lift_apply, partial_F]
  ring

theorem lift_den (m : Move) : lift m (den m) = 0 := by
  simp [lift_apply, raw_den, partial_den]

theorem lift_axis (m : Move) : lift m (X (axis m)) = -raw m F := by
  simp [lift_apply, raw_axis, pderiv_X]

theorem axis_speed_free (m : Move) : pderiv (axis m) (raw m F) = 0 := by
  rw [partial_raw, partial_F, raw_den]

theorem raw_nil (m : Move) (p : S) : dies (raw m) p := by
  apply nil_all
  intro i
  refine ⟨3, ?_⟩
  change raw m (raw m (raw m (X i))) = 0
  cases m <;> fin_cases i <;> simp [raw_X, speed, v]

theorem free_nil (m : Move) (p : S) (hp : pderiv (axis m) p = 0) :
    p ∈ nilAlg (lift m) := by
  apply nil_transfer (lift m) (raw m) (den m) (lift_den m)
    (fun q => pderiv (axis m) q = 0) _ _ p hp (raw_nil m p)
  · intro q hq
    simp [partial_raw, hq]
  · intro q hq
    simp [lift_apply, hq]

theorem lift_nil (m : Move) (p : S) : dies (lift m) p := by
  apply nil_all
  intro i
  by_cases hi : i = axis m
  · subst i
    apply nil_pre
    rw [lift_axis]
    exact (nilAlg (lift m)).neg_mem (free_nil m _ (axis_speed_free m))
  · apply free_nil
    simp [pderiv_X, hi]

theorem six_lnds :
    ∃ E : Move → Derivation ℂ A A,
      (∀ m p, E m (π p) = π (lift m p)) ∧ ∀ m q, dies (E m) q := by
  choose E hE hn using fun m => descend_principal F (lift m) (lift_F m) (lift_nil m)
  exact ⟨E, hE, hn⟩

def t₀ : S := a * v 4 + b * v 5
def enc : Fin 7 → S :=
  ![v 0, v 1, v 2, v 3, t₀, (1+r*t₀)*v 4 + b*v 6, (1+r*t₀)*v 5 - a*v 6]
def chart : S →ₐ[ℂ] S := aeval enc
theorem chart_X (j : Fin 7) : chart (v j) = enc j := aeval_X _ _
theorem chart_a : chart a = a := by simp [a, chart_X, enc]
theorem chart_b : chart b = b := by simp [b, chart_X, enc]
theorem chart_r : chart r = r := by simp [r, chart_X, enc]
theorem chart_F : chart F = 0 := by
  simp [F, chart_a, chart_b, chart_r, chart_X, enc, t₀]
  ring

theorem chart_zero {p : S} (hp : π p = 0) : chart p = 0 := by
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp)
  rw [map_mul, chart_F, zero_mul]

def α : S := -(v 2 * v 2 * v 4 * v 4)
def β : S := v 0 * v 4 * v 4
def u₁ : S := (1-r*v 4)*v 5 + α*v 4
def v₁ : S := (1-r*v 4)*v 6 + β*v 4
def w₁ : S := β*v 5 - α*v 6
def dec : Fin 7 → S := ![v 0, v 1, v 2, v 3, u₁, v₁, w₁]
def back : S →ₐ[ℂ] A := aeval (fun j => π (dec j))
theorem back_X (j : Fin 7) : back (v j) = π (dec j) := aeval_X _ _
theorem back_a : back a = π a := by simp [a, back_X, dec]
theorem back_b : back b = π b := by simp [b, back_X, dec]
theorem back_r : back r = π r := by simp [r, back_X, dec]

theorem decoder_id {R : Type*} [CommRing R] (a b r T U V α β : R)
    (hF : a*U + b*V = (1+r*T)*T) (hs : a*α + b*β = (r*T)^2) :
    let u := (1-r*T)*U + α*T
    let v := (1-r*T)*V + β*T
    let w := β*U - α*V
    a*u+b*v = T ∧ (1+r*T)*u+b*w = U ∧ (1+r*T)*v-a*w = V := by
  dsimp only
  constructor
  · linear_combination (1-r*T)*hF + T*hs
  constructor
  · linear_combination U*hs - α*hF
  · linear_combination V*hs - β*hF

set_option maxHeartbeats 1200000 in
theorem dec_eqs :
    π a * π u₁ + π b * π v₁ = π (v 4) ∧
    (1+π r*π (v 4))*π u₁ + π b*π w₁ = π (v 5) ∧
    (1+π r*π (v 4))*π v₁ - π a*π w₁ = π (v 6) := by
  have hf : π F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton F))
  have hf' : π a * π (v 5) + π b * π (v 6) = (1+π r*π (v 4))*π (v 4) := by
    simp only [F, map_sub, map_add, map_mul] at hf
    linear_combination hf
  have hs : a*α + b*β = (r*v 4)^2 := by unfold a b r α β; ring
  have hs' := congrArg π hs
  simp only [map_add, map_mul, map_pow] at hs'
  simpa only [u₁, v₁, w₁, map_sub, map_one, map_mul, map_add] using
    decoder_id _ _ _ _ _ _ _ _ hf' hs'

theorem back_t : back t₀ = π (v 4) := by
  rw [t₀, map_add, map_mul, map_mul, back_a, back_b, back_X, back_X]
  exact dec_eqs.1

set_option maxHeartbeats 1000000 in
theorem back_chart : back.comp chart = π := by
  apply MvPolynomial.algHom_ext
  intro j
  change back (chart (v j)) = π (v j)
  rw [chart_X]
  fin_cases j
  · exact back_X 0
  · exact back_X 1
  · exact back_X 2
  · exact back_X 3
  · exact back_t
  · change back ((1+r*t₀)*v 4 + b*v 6) = _
    simp only [map_add, map_one, map_mul, back_r, back_t, back_b, back_X]
    exact dec_eqs.2.1
  · change back ((1+r*t₀)*v 5 - a*v 6) = _
    simp only [map_sub, map_add, map_one, map_mul, back_r, back_t, back_a, back_X]
    exact dec_eqs.2.2

theorem chart_reflects_constants (p : S) (c : ℂ) (h : chart p = C c) :
    π p = algebraMap ℂ A c := by
  calc
    π p = (back.comp chart) p := by rw [back_chart]
    _ = back (C c) := congrArg back h
    _ = algebraMap ℂ A c := back.commutes c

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

theorem point_minor :
    Matrix.det (!![(0:ℂ),2,2; 2,1,0; 2,0,0] : Matrix (Fin 3) (Fin 3) ℂ) = -4 := by
  norm_num [Matrix.det_fin_three]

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

set_option maxHeartbeats 800000 in
theorem map_raw (φ : S →ₐ[ℂ] S) (m : Move) (p : S) :
    φ (raw m p) = dir (φ (v 0)) (φ (v 1)) (φ (v 2)) (φ (v 3)) m
      (fun i => φ (pderiv i p)) := by
  have H := qc_chain (AlgHom.id ℂ S) (raw m)
    (fun c => (raw m).map_algebraMap c) (fun u w => (raw m).map_add u w)
    (by intro u w; simp only [AlgHom.id_apply, Derivation.leibniz, smul_eq_mul]; ring) p
  rw [H, map_sum]
  simp only [raw_X, AlgHom.id_apply, map_mul]
  cases m <;> simp [Fin.sum_univ_succ, dir, speed, two_mul]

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

theorem open_nonzero :
    a ≠ 0 ∧ b ≠ 0 ∧ v 1 ≠ 0 ∧ (v 2)^2 - v 1 * v 3 ≠ 0 := by
  let pt : Fin 7 → ℂ := ![2,1,1,0,0,0,0]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro he <;>
    have hh := congrArg (eval pt) he <;> norm_num [a, b, v, pt] at hh

set_option maxHeartbeats 1000000 in
theorem kernel_lifts (p : S) (hp : ∀ m, π (lift m p) = 0) :
    ∃ c : ℂ, π p = algebraMap ℂ A c := by
  obtain ⟨ha, hb, hy, hm⟩ := open_nonzero
  have hd (m : Move) : chart (den m) = denCoeff a b m := by
    cases m <;> first | exact chart_a | exact chart_b
  have hx : chart (v 0) = v 0 := chart_X 0
  have hy' : chart (v 1) = v 1 := chart_X 1
  have hz : chart (v 2) = v 2 := chart_X 2
  have hh : chart (v 3) = v 3 := chart_X 3
  have f₅ : chart (pderiv 5 F) = a :=
    (congrArg chart (partial_F .dt)).trans chart_a
  have f₆ : chart (pderiv 6 F) = b :=
    (congrArg chart (partial_F .cross)).trans chart_b
  have H := conormal (v 0) (v 1) (v 2) (v 3) a b
    (fun j => chart (pderiv j p)) (fun j => chart (pderiv j F)) f₅ f₆ hy hm hb
    (fun m => by
      have h := chart_zero (hp m)
      simpa only [lift_apply, map_sub, map_mul, hd, map_raw, hx, hy', hz, hh] using h)
  exact ⟨(chart p).coeff 0, chart_reflects_constants p _
    (pull_constant chart F p a 5 chart_F ha H)⟩

theorem six_lnds_scalar_kernel :
    ∃ E : Move → Derivation ℂ A A,
      (∀ m p, E m (π p) = π (lift m p)) ∧ (∀ m q, dies (E m) q) ∧
      ∀ q : A, (∀ m, E m q = 0) ↔ ∃ c : ℂ, q = algebraMap ℂ A c := by
  obtain ⟨E, hE, hn⟩ := six_lnds
  refine ⟨E, hE, hn, ?_⟩
  intro q
  constructor
  · obtain ⟨p, rfl⟩ := (show Function.Surjective π from Ideal.Quotient.mk_surjective) q
    intro h
    exact kernel_lifts p (fun m => (hE m p).symm.trans (h m))
  · rintro ⟨c, rfl⟩ m
    exact (E m).map_algebraMap c

theorem makar_limanov_sixfold (q : A) :
    (∀ D : Derivation ℂ A A, (∀ p, dies D p) → D q = 0) ↔
      ∃ c : ℂ, q = algebraMap ℂ A c := by
  obtain ⟨E, _, hn, hE⟩ := six_lnds_scalar_kernel
  constructor
  · exact fun h => (hE q).mp (fun m => h (E m) (hn m))
  · rintro ⟨c, rfl⟩ D _
    exact D.map_algebraMap c

end
end SixFields
```
