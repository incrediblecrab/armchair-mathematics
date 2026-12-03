import Mathlib

namespace Problem

def IsCoordinate (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (φ : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) (i : Fin n), φ (MvPolynomial.X i) = F

def QuotientIsPolynomialRing (n : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Nonempty ((MvPolynomial (Fin n) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ] MvPolynomial (Fin (n - 1)) ℂ)

def P : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ F : MvPolynomial (Fin n) ℂ, QuotientIsPolynomialRing n F → IsCoordinate n F


namespace Plateau
open Polynomial
noncomputable section

abbrev A := MvPolynomial (Fin 3) ℂ
def x : A := MvPolynomial.X 0
def y : A := MvPolynomial.X 1
def z : A := MvPolynomial.X 2
def W (m : ℕ) : A := y + z * x ^ m
def F (m : ℕ) : A := x + W m ^ 2

def forwardMap (m : ℕ) : A →ₐ[ℂ] A :=
  MvPolynomial.aeval ![F m, W m, z]

def inverseMap (m : ℕ) : A →ₐ[ℂ] A :=
  MvPolynomial.aeval ![x - y ^ 2, y - z * (x - y ^ 2) ^ m, z]

theorem isCoordinate (m : ℕ) : IsCoordinate 3 (F m) := by
  let e := AlgEquiv.ofAlgHom (forwardMap m) (inverseMap m)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [AlgHom.comp_apply, forwardMap, inverseMap, F, W, x, y, z])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [AlgHom.comp_apply, forwardMap, inverseMap, F, W, x, y, z])
  refine ⟨e, 0, ?_⟩
  change forwardMap m (MvPolynomial.X 0) = F m
  simp [forwardMap]

def origin : A →ₐ[ℂ] ℂ := MvPolynomial.aeval ![0, 0, 1]

variable (δ : Derivation ℂ A A)

def Traces (a : A) (p : Polynomial ℂ) : Prop :=
  ∀ n : ℕ, ((⇑derivative)^[n] p).eval 0 = origin ((⇑δ)^[n] a)

private theorem iter_add' {S : Type*} [Add S] (T : S → S)
    (hT : ∀ a b, T (a + b) = T a + T b) (n : ℕ) (a b : S) :
    T^[n] (a + b) = T^[n] a + T^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, hT, ih]; rfl

variable {δ} {a b : A} {p q : Polynomial ℂ}

theorem traces_deriv (ha : Traces δ a p) : Traces δ (δ a) (derivative p) := by
  intro n
  simpa only [Function.iterate_succ_apply] using ha (n + 1)

theorem traces_add (ha : Traces δ a p) (hb : Traces δ b q) :
    Traces δ (a + b) (p + q) := by
  intro n
  rw [iter_add' _ (map_add derivative), iter_add' _ (map_add δ), eval_add,
    map_add, ha n, hb n]

theorem traces_mul (ha : Traces δ a p) (hb : Traces δ b q) :
    Traces δ (a * b) (p * q) := by
  intro n
  induction n generalizing a b p q with
  | zero =>
    change (p * q).eval 0 = origin (a * b)
    rw [eval_mul, map_mul, show p.eval 0 = origin a from ha 0,
      show q.eval 0 = origin b from hb 0]
  | succ n ih =>
    have h₁ : δ (a * b) = δ a * b + a * δ b := by
      rw [δ.leibniz]; simp only [smul_eq_mul]; ring
    have h₂ : derivative (p * q) = derivative p * q + p * derivative q := by
      rw [derivative_mul]
    rw [Function.iterate_succ_apply (⇑derivative) n,
      Function.iterate_succ_apply (⇑δ) n, h₁, h₂, iter_add' _ (map_add derivative),
      iter_add' _ (map_add δ), eval_add, map_add]
    exact congrArg₂ (· + ·) (ih (traces_deriv ha) hb) (ih ha (traces_deriv hb))

theorem traces_iff_coeff : Traces δ a p ↔
    ∀ n : ℕ, (n.factorial : ℂ) * p.coeff n = origin ((⇑δ)^[n] a) := by
  simp only [Traces, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul]

theorem traces_unique (hp : Traces δ a p) (hq : Traces δ a q) : p = q := by
  ext n
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  exact mul_left_cancel₀ hn ((traces_iff_coeff.mp hp n).trans (traces_iff_coeff.mp hq n).symm)

theorem traces_one : Traces δ 1 1 := by
  intro n
  cases n with
  | zero => simp
  | succ n =>
    simp [Function.iterate_succ_apply, δ.map_one_eq_zero,
      Function.iterate_fixed (map_zero derivative), Function.iterate_fixed (map_zero δ)]

theorem traces_pow (ha : Traces δ a p) (m : ℕ) : Traces δ (a ^ m) (p ^ m) := by
  induction m with
  | zero => simpa using (traces_one (δ := δ))
  | succ n ih => simpa only [pow_succ] using traces_mul ih ha

def jet (δ : Derivation ℂ A A) (a : A) (s : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range s, monomial i (origin ((⇑δ)^[i] a) / (i.factorial : ℂ))

theorem jet_coeff (s n : ℕ) :
    (jet δ a s).coeff n =
      if n < s then origin ((⇑δ)^[n] a) / (n.factorial : ℂ) else 0 := by
  classical
  simp [jet, coeff_monomial, Finsupp.single_apply]

theorem traces_jet {s : ℕ} (h : (⇑δ)^[s] a = 0) : Traces δ a (jet δ a s) := by
  apply traces_iff_coeff.mpr
  intro n
  rw [jet_coeff]
  split_ifs with hn
  · have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
    rw [Nat.add_comm s j, Function.iterate_add_apply, h]
    simp [Function.iterate_fixed (map_zero δ) j]

theorem traces_X (h₀ : origin a = 0) (h₁ : δ a = 1) : Traces δ a X := by
  intro n
  cases n with
  | zero => simpa using h₀.symm
  | succ n =>
    rw [Function.iterate_succ_apply (⇑derivative), Function.iterate_succ_apply (⇑δ),
      derivative_X, h₁]
    exact traces_one (δ := δ) n

theorem orbit_from_generator_cutoff {m s : ℕ} (hm : 0 < m) (hF : δ (F m) = 1)
    (hs : ∀ i : Fin 3, (⇑δ)^[s] (MvPolynomial.X i) = 0) :
    ∃ u v w : Polynomial ℂ, w.eval 0 = 1 ∧ u + (v + w * u ^ m) ^ 2 = X ∧
      ∀ n ≥ s, v.coeff n = 0 := by
  let J := fun i : Fin 3 => jet δ (MvPolynomial.X i) s
  have hJ (i : Fin 3) : Traces δ (MvPolynomial.X i) (J i) := traces_jet (hs i)
  refine ⟨J 0, J 1, J 2, ?_, ?_, ?_⟩
  · simpa [origin] using hJ 2 0
  · apply traces_unique (a := F m)
    · exact traces_add (hJ 0) (traces_pow (traces_add (hJ 1)
        (traces_mul (hJ 2) (traces_pow (hJ 0) m))) 2)
    · exact traces_X (by simp [F, W, x, y, z, origin, zero_pow hm.ne']) hF
  · intro n hn
    simp [J, jet_coeff, Nat.not_lt_of_ge hn]

theorem degree_obstruction {m : ℕ} (hm : 0 < m) (u v z' : Polynomial ℂ)
    (hz : z' ≠ 0) (h : u + (v + z' * u ^ m) ^ 2 = X) : m ≤ v.natDegree := by
  let w := v + z' * u ^ m
  have hx : u = X - w ^ 2 := by rw [← h]; dsimp [w]; ring
  have hp : (w ^ 2).natDegree = 2 * w.natDegree := by rw [natDegree_pow]
  have hwx : w.natDegree < u.natDegree := by
    by_cases hw : w.natDegree = 0
    · have hlt : (w ^ 2).natDegree < (X : Polynomial ℂ).natDegree := by simp [hp, hw]
      rw [hx, natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X, hw]
      decide
    · have hlt : (X : Polynomial ℂ).natDegree < (w ^ 2).natDegree := by
        rw [natDegree_X, hp]; omega
      rw [hx, natDegree_sub_eq_right_of_natDegree_lt hlt, hp]
      omega
  have hun : u ≠ 0 := by intro he; simp [he] at hwx
  have hd : (z' * u ^ m).natDegree = z'.natDegree + m * u.natDegree := by
    rw [natDegree_mul hz (pow_ne_zero _ hun), natDegree_pow]
  have h₁ : u.natDegree ≤ m * u.natDegree := by
    simpa using Nat.mul_le_mul_right u.natDegree hm
  have h₂ : m ≤ m * u.natDegree := by
    have hpos : 1 ≤ u.natDegree := by omega
    simpa using Nat.mul_le_mul_left m hpos
  have hlt : w.natDegree < (z' * u ^ m).natDegree := by omega
  have hy : v = w - z' * u ^ m := by dsimp [w]; ring
  rw [hy, natDegree_sub_eq_right_of_natDegree_lt hlt, hd]
  omega

theorem generator_survives {m s : ℕ} (hm : 0 < m) (hs : s ≤ m) (hF : δ (F m) = 1) :
    ∃ i : Fin 3, (⇑δ)^[s] (MvPolynomial.X i) ≠ 0 := by
  by_contra! h
  obtain ⟨u, v, w, hw, he, hc⟩ := orbit_from_generator_cutoff hm hF h
  have hwn : w ≠ 0 := by rintro rfl; simp at hw
  have hd := degree_obstruction hm u v w hwn he
  have hv : v ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hd; omega
  exact (leadingCoeff_ne_zero.mpr hv) (by
    simpa only [coeff_natDegree] using hc v.natDegree (hs.trans hd))

def weight (m : ℕ) : A := MvPolynomial.C (m : ℂ) * z * x ^ (m - 1)
def D (m : ℕ) : Derivation ℂ A A :=
  MvPolynomial.pderiv 0 - weight m • MvPolynomial.pderiv 1

@[simp] theorem Dx (m : ℕ) : D m x = 1 := by
  simp [D, x, MvPolynomial.pderiv_X]

@[simp] theorem Dy (m : ℕ) : D m y = -weight m := by
  simp [D, y, MvPolynomial.pderiv_X, smul_eq_mul]

@[simp] theorem Dz (m : ℕ) : D m z = 0 := by
  simp [D, z, MvPolynomial.pderiv_X]

theorem Dmon (m r : ℕ) (c : A) (hc : D m c = 0) :
    D m (c * x ^ r) = (r • c) * x ^ (r - 1) := by
  rw [(D m).leibniz, (D m).leibniz_pow, hc, Dx]
  simp [smul_eq_mul, nsmul_eq_mul]; ring

@[simp] theorem DW (m : ℕ) : D m (W m) = 0 := by
  rw [W, map_add, Dy, Dmon _ _ _ (Dz _)]
  simp [weight, nsmul_eq_mul]

@[simp] theorem DF (m : ℕ) : D m (F m) = 1 := by
  rw [F, map_add, Dx, (D m).leibniz_pow, DW]
  simp

theorem killMon (m r : ℕ) (c : A) (hc : D m c = 0) :
    (⇑(D m))^[r+1] (c * x ^ r) = 0 := by
  induction r generalizing c with
  | zero => simpa using hc
  | succ r ih =>
    rw [Function.iterate_succ_apply, Dmon _ _ _ hc, Nat.succ_sub_one]
    apply ih
    simp [hc]

theorem kill_generators {m : ℕ} (hm : 0 < m) (i : Fin 3) :
    (⇑(D m))^[m+1] (MvPolynomial.X i) = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  fin_cases i
  · change (⇑(D (r+1)))^[r+1+1] x = 0
    rw [Function.iterate_succ_apply, Dx, Function.iterate_succ_apply,
      (D _).map_one_eq_zero, Function.iterate_fixed (map_zero (D _))]
  · change (⇑(D (r+1)))^[r+1+1] y = 0
    rw [Function.iterate_succ_apply, Dy]
    have he : -weight (r+1) = (-((r+1) • z)) * x ^ r := by
      simp [weight, nsmul_eq_mul]
    rw [he]
    apply killMon
    simp
  · change (⇑(D (r+1)))^[r+1+1] z = 0
    rw [Function.iterate_succ_apply, Dz, Function.iterate_fixed (map_zero (D _))]

theorem D_degree {m : ℕ} (hm : 0 < m) (i : Fin 3) :
    ((D m) (MvPolynomial.X i)).totalDegree ≤ m := by
  fin_cases i
  · change ((D m) x).totalDegree ≤ m
    simp
  · change ((D m) y).totalDegree ≤ m
    rw [Dy, MvPolynomial.totalDegree_neg, weight]
    calc
      _ ≤ (MvPolynomial.C (m : ℂ) * z).totalDegree + (x ^ (m-1)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ ((MvPolynomial.C (m : ℂ) : A).totalDegree + z.totalDegree) +
          (m-1) * x.totalDegree :=
        Nat.add_le_add (MvPolynomial.totalDegree_mul _ _) (MvPolynomial.totalDegree_pow _ _)
      _ ≤ m := by
        rw [MvPolynomial.totalDegree_C, z, x, MvPolynomial.totalDegree_X,
          MvPolynomial.totalDegree_X, Nat.mul_one]
        omega
  · change ((D m) z).totalDegree ≤ m
    simp

def active (δ : Derivation ℂ A A) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (k + 1)).filter fun j =>
    ∃ i : Fin 3, (⇑δ)^[j] (MvPolynomial.X i) ≠ 0

theorem mem_active {j k : ℕ} : j ∈ active δ k ↔
    j ≤ k ∧ ∃ i : Fin 3, (⇑δ)^[j] (MvPolynomial.X i) ≠ 0 := by
  classical
  simp [active]

def height (δ : Derivation ℂ A A) (k : ℕ) : ℕ := (active δ k).sup id

theorem height_le_window (k : ℕ) : height δ k ≤ k := by
  apply Finset.sup_le
  intro j hj
  exact (mem_active.mp hj).1

theorem height_le_of_cutoff {k s : ℕ}
    (hc : ∀ i : Fin 3, (⇑δ)^[s+1] (MvPolynomial.X i) = 0) : height δ k ≤ s := by
  apply Finset.sup_le
  intro j hj
  change j ≤ s
  by_contra! h
  obtain ⟨i, hi⟩ := (mem_active.mp hj).2
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ j by omega)
  apply hi
  rw [hv, Nat.add_comm (s+1) v, Function.iterate_add_apply, hc i,
    Function.iterate_fixed (map_zero δ)]

def scores (m k : ℕ) : Set ℕ :=
  insert k {d | ∃ δ : Derivation ℂ A A, δ (F m) = 1 ∧
    (∀ i : Fin 3, (δ (MvPolynomial.X i)).totalDegree ≤ k) ∧ height δ k = d}

theorem sharp_profile {m : ℕ} (hm : 0 < m) (k : ℕ) :
    IsLeast (scores m k) (min k m) := by
  have low (δ : Derivation ℂ A A) (hδ : δ (F m) = 1) : min k m ≤ height δ k := by
    have hj : min k m ∈ active δ k := mem_active.mpr
      ⟨min_le_left _ _, generator_survives hm (min_le_right _ _) hδ⟩
    exact Finset.le_sup (f := id) hj
  constructor
  · by_cases hkm : k ≤ m
    · rw [min_eq_left hkm]
      exact Set.mem_insert k _
    · have hmk : m ≤ k := by omega
      rw [min_eq_right hmk]
      apply Set.mem_insert_of_mem
      refine ⟨D m, DF m, fun i => (D_degree hm i).trans hmk, le_antisymm ?_ ?_⟩
      · exact height_le_of_cutoff (kill_generators hm)
      · simpa only [min_eq_right hmk] using low (D m) (DF m)
  · rintro d (rfl | ⟨δ, hδ, _, rfl⟩)
    · exact min_le_left _ _
    · exact low δ hδ

theorem expanded_F (m : ℕ) :
    F m = x + y ^ 2 + 2 * y * z * x ^ m + z ^ 2 * x ^ (2 * m) := by
  rw [Nat.mul_comm 2 m, pow_mul]
  unfold F W
  ring

theorem coordinate_with_exact_profile {m : ℕ} (hm : 0 < m) :
    IsCoordinate 3 (F m) ∧ ∀ k : ℕ, IsLeast (scores m k) (min k m) :=
  ⟨isCoordinate m, sharp_profile hm⟩

end
end Plateau



end Problem
