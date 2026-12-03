import StapledonEhrhart.FreeSum
import StapledonEhrhart.Counting
import StapledonEhrhart.Determinants

/-!
# The equivariant Ehrhart series of the free sum, for every m

* The fixed lattice points of mP are the points (u, v, h) with h = m, u fixed (all u for g = 1,
  u₀ = 0 for σ) and (v, h − gauge u) in the cone over Q (`fixedLatticePoints_eq`).
* The cone over Q is parametrised by (k, a, n) ∈ Fin W × ℕ × ℕⁿ through
  v_j = n_j − w_j a − ⌊w_j k / W⌋, s = htk k + a + Σ n (`vOf`, `sOf`): writing D = s − Σv as
  aW + k with 0 ≤ k < W, the conditions W v_j + w_j D ≥ 0 say exactly n_j ≥ 0. So its Ehrhart
  series is (Σ_{k<W} X^{htk k}) / (1 − X)^(n+1) (`gs_dB`).
* The cube part is graded by the gauge, an integer: #{u : gauge u ≤ r} = (r + 1)³ + r³ for g = 1
  and (2⌊r/2⌋ + 1)² for σ (`card_cube`, `card_sq`), by explicit bijections with boxes.
* `ehrhart_eq`: Σ_m #(mP)^g X^m = gs(gauge on the g-fixed u) · gs(cone over Q).
* `phi_one`, `phi_sigma`: φ[t](1) = (1 + 5t + 5t² + t³) · H_Q(t) and
  (1 + t) · φ[t](σ) = (1 + 6t² + t⁴) · H_Q(t), where H_Q = Σ_{k<W} t^{htk k} is h*_Q.
-/

namespace Stapledon124

open Stapledon122 (toReal polytope fixedLatticePoints ehrhartSeries phiSeries phi IsSetup)
open Stapledon122 (gs FinFib I I_mul gs_prod gs_nat gs_pi gs_fintype finFib_prod finFib_nat finFib_pi
  finFib_fintype Param charpolyRev_fromBlocks_diag charpolyRev_one)
open Finset Matrix PowerSeries
open scoped Pointwise

/-! ## The cone over Q -/

section Simplex
variable {n : ℕ} (w : Fin n → ℕ)

/-- ⌊w_j k / W⌋. -/
def fl (j : Fin n) (k : ℕ) : ℕ := w j * k / Wt w

/-- The height of the k-th box point of Q: k − Σ_j ⌊w_j k / W⌋. -/
def htk (k : ℕ) : ℕ := k - ∑ j, fl w j k

theorem sum_fl_le (k : ℕ) : ∑ j, fl w j k ≤ k := by
  have h1 : (∑ j, fl w j k) * Wt w ≤ (∑ j, w j) * k := by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => Nat.div_mul_le_self _ _
  have h2 : (∑ j, w j) * k ≤ k * Wt w := by
    unfold Wt
    nlinarith
  exact Nat.le_of_mul_le_mul_right (h1.trans h2) (Wt_pos w)

abbrev SB (n : ℕ) (w : Fin n → ℕ) := Fin (Wt w) × (ℕ × (Fin n → ℕ))

def vOf (b : SB n w) : Fin n → ℤ := fun j => (b.2.2 j : ℤ) - w j * b.2.1 - fl w j b.1

def dT (q : ℕ × (Fin n → ℕ)) : ℕ := 1 * q.1 + 1 * ∑ i, q.2 i

def dB (b : SB n w) : ℕ := htk w b.1 + dT b.2

theorem htk_cast (k : ℕ) : (htk w k : ℤ) = k - ∑ j, (fl w j k : ℤ) := by
  rw [htk, Nat.cast_sub (sum_fl_le w k)]
  push_cast
  ring

/-- s − Σ v = aW + k. -/
theorem D_eq (b : SB n w) :
    (dB w b : ℤ) - ∑ j, vOf w b j = b.2.1 * Wt w + b.1 := by
  simp only [dB, dT, vOf, Nat.cast_add, Nat.cast_mul, Nat.cast_one, one_mul, htk_cast,
    Nat.cast_sum, Finset.sum_sub_distrib, Wt_int]
  rw [← Finset.sum_mul]
  ring

theorem vOf_mem (b : SB n w) : CQ w (vOf w b) (dB w b) := by
  refine ⟨?_, fun k => ?_⟩
  · rw [D_eq]
    positivity
  · rw [D_eq]
    have h : (Wt w : ℤ) * (fl w k b.1 : ℤ) ≤ (w k : ℤ) * b.1 := by
      have := Nat.mul_div_le (w k * b.1) (Wt w)
      unfold fl
      exact_mod_cast this
    simp only [vOf]
    nlinarith [Nat.cast_nonneg (α := ℤ) (b.2.2 k)]

theorem vOf_inj {b b' : SB n w} (hv : vOf w b = vOf w b') (hs : dB w b = dB w b') : b = b' := by
  have hD := D_eq w b
  rw [hv, hs, D_eq w b'] at hD
  have hD' : b'.2.1 * Wt w + (b'.1 : ℕ) = b.2.1 * Wt w + (b.1 : ℕ) := by exact_mod_cast hD
  have hW := Wt_pos w
  have hk : (b'.1 : ℕ) = b.1 := by
    have e1 := congrArg (· % Wt w) hD'
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt b'.1.isLt, Nat.mod_eq_of_lt b.1.isLt,
      Nat.mul_comm _ (Wt w), Nat.mul_add_mod_of_lt b'.1.isLt, Nat.mul_add_mod_of_lt b.1.isLt] at e1
    exact e1
  have ha : b'.2.1 = b.2.1 := by
    rw [hk] at hD'
    have := Nat.add_right_cancel hD'
    exact Nat.eq_of_mul_eq_mul_right hW this
  have hn : b'.2.2 = b.2.2 := by
    funext j
    have := congrFun hv j
    simp only [vOf, ha, hk] at this
    have h2 : (b.2.2 j : ℤ) = b'.2.2 j := by linarith
    exact_mod_cast h2.symm
  obtain ⟨k, a, m⟩ := b
  obtain ⟨k', a', m'⟩ := b'
  simp only at hk ha hn
  rw [Fin.ext hk, ha, hn]

theorem vOf_surj (v : Fin n → ℤ) (s : ℤ) (h : CQ w v s) :
    ∃ b : SB n w, vOf w b = v ∧ (dB w b : ℤ) = s := by
  obtain ⟨h1, h2⟩ := h
  have hW := Wt_pos w
  set D := s - ∑ j, v j with hD
  let a : ℕ := D.toNat / Wt w
  let k : Fin (Wt w) := ⟨D.toNat % Wt w, Nat.mod_lt _ hW⟩
  have hDak : D = a * Wt w + k := by
    have := Nat.div_add_mod D.toNat (Wt w)
    have e : (D.toNat : ℤ) = D := Int.toNat_of_nonneg h1
    rw [← e]
    simp only [a, k]
    push_cast
    linarith [congrArg (fun x : ℕ => (x : ℤ)) this, (by push_cast; ring :
      ((Wt w * (D.toNat / Wt w) : ℕ) : ℤ) = ((D.toNat / Wt w : ℕ) : ℤ) * Wt w)]
  have hX : ∀ j, 0 ≤ v j + w j * a + fl w j k := by
    intro j
    have hj := h2 j
    rw [hDak] at hj
    have hdm := Nat.div_add_mod (w j * (k : ℕ)) (Wt w)
    have hlt := Nat.mod_lt (w j * (k : ℕ)) hW
    have hdm' : (w j : ℤ) * (k : ℕ) = (Wt w : ℤ) * (fl w j k : ℤ) + ((w j * (k : ℕ)) % Wt w : ℕ) := by
      unfold fl
      exact_mod_cast hdm.symm
    have hlt' : (((w j * (k : ℕ)) % Wt w : ℕ) : ℤ) < Wt w := by exact_mod_cast hlt
    have hW' : (0 : ℤ) < Wt w := by exact_mod_cast hW
    by_contra hneg
    push_neg at hneg
    have : v j + w j * a + fl w j k ≤ -1 := by omega
    nlinarith [Nat.cast_nonneg (α := ℤ) ((w j * (k : ℕ)) % Wt w)]
  refine ⟨(k, a, fun j => (v j + w j * a + fl w j k).toNat), ?_, ?_⟩
  · funext j
    simp only [vOf]
    rw [Int.toNat_of_nonneg (hX j)]
    ring
  · have hv : vOf w (k, a, fun j => (v j + w j * a + fl w j k).toNat) = v := by
      funext j
      simp only [vOf]
      rw [Int.toNat_of_nonneg (hX j)]
      ring
    have := D_eq w (k, a, fun j => (v j + w j * a + fl w j k).toNat)
    rw [hv] at this
    simp only at this
    rw [← hDak] at this
    linarith

theorem finFib_dT : FinFib (dT (n := n)) :=
  finFib_prod _ _ (finFib_nat 1 one_pos) (finFib_pi n 1 one_pos)

theorem finFib_dB : FinFib (dB w) :=
  finFib_prod (fun k : Fin (Wt w) => htk w k) dT (finFib_fintype _) finFib_dT

/-- The Ehrhart series of the cone over Q: h*_Q / (1 − X)^(n+1). -/
theorem gs_dB : gs (dB w) = (∑ k : Fin (Wt w), (X : PowerSeries ℤ) ^ htk w k) * (I 1 * I 1 ^ n) := by
  have h1 : gs (dB w) = gs (fun k : Fin (Wt w) => htk w k) * gs (dT (n := n)) :=
    gs_prod (fun k : Fin (Wt w) => htk w k) dT (finFib_fintype _) finFib_dT
  have h2 : gs (dT (n := n)) = I 1 * I 1 ^ n := by
    have := gs_prod (fun a : ℕ => 1 * a) (fun y : Fin n → ℕ => 1 * ∑ i, y i)
      (finFib_nat 1 one_pos) (finFib_pi n 1 one_pos)
    rw [gs_nat 1 one_pos, gs_pi n 1 one_pos] at this
    exact this
  have h3 : gs (fun k : Fin (Wt w) => htk w k) = ∑ k : Fin (Wt w), (X : PowerSeries ℤ) ^ htk w k :=
    gs_fintype _
  rw [h1, h2, h3]

end Simplex

/-! ## Counting the cube part by the gauge -/

theorem gauge_toNat_le (u : Fin 3 → ℤ) (r : ℕ) :
    (gauge u).toNat ≤ r ↔ (-(r : ℤ) ≤ u 0 ∧ u 0 ≤ r) ∧ (-(r : ℤ) ≤ u 0 + 2 * u 1 ∧
      u 0 + 2 * u 1 ≤ r) ∧ (-(r : ℤ) ≤ u 0 + 2 * u 2 ∧ u 0 + 2 * u 2 ≤ r) := by
  rw [Int.toNat_le, gauge, xyz0, xyz1, xyz2, max_le_iff, max_le_iff, abs_le, abs_le, abs_le]

theorem gauge_nonneg (u : Fin 3 → ℤ) : 0 ≤ gauge u :=
  le_max_of_le_left (abs_nonneg _)

/-- Σ_r #{s : d s ≤ r} X^r = gs d · 1/(1 − X). -/
theorem gs_mul_I1 {S : Type} (d : S → ℕ) (hd : FinFib d) :
    gs d * I 1 = PowerSeries.mk fun r => (Nat.card {s // d s ≤ r} : ℤ) := by
  have h := gs_prod d (fun k : ℕ => 1 * k) hd (finFib_nat 1 one_pos)
  rw [gs_nat 1 one_pos] at h
  rw [← h]
  apply PowerSeries.ext
  intro r
  simp only [gs, PowerSeries.coeff_mk]
  congr 1
  exact Nat.card_congr
    { toFun := fun p => ⟨p.1.1, by have := p.2; simp only [one_mul] at this; omega⟩
      invFun := fun s => ⟨(s.1, r - d s.1), by have := s.2; simp only [one_mul]; omega⟩
      left_inv := by
        rintro ⟨⟨s, k⟩, hk⟩
        simp only [one_mul] at hk
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        omega
      right_inv := by
        rintro ⟨s, hs⟩
        rfl }

/-- The lattice points of rE, by parity of x + r: (r + 1)³ + r³. -/
def cubeEquiv (r : ℕ) :
    {u : Fin 3 → ℤ // (gauge u).toNat ≤ r} ≃ (Fin 3 → Fin (r + 1)) ⊕ (Fin 3 → Fin r) where
  toFun u :=
    if hp : (u.1 0 + r) % 2 = 0 then
      .inl fun i => ⟨((xyz u.1 i + r) / 2).toNat, by
        have h := (gauge_toNat_le u.1 r).1 u.2
        fin_cases i <;> simp [xyz] <;> omega⟩
    else
      .inr fun i => ⟨((xyz u.1 i + r - 1) / 2).toNat, by
        have h := (gauge_toNat_le u.1 r).1 u.2
        fin_cases i <;> simp [xyz] <;> omega⟩
  invFun
    | .inl f => ⟨![2 * (f 0 : ℤ) - r, (f 1 : ℤ) - f 0, (f 2 : ℤ) - f 0], by
        rw [gauge_toNat_le]
        have h0 := (f 0).isLt
        have h1 := (f 1).isLt
        have h2 := (f 2).isLt
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons]
        omega⟩
    | .inr f => ⟨![2 * (f 0 : ℤ) - r + 1, (f 1 : ℤ) - f 0, (f 2 : ℤ) - f 0], by
        rw [gauge_toNat_le]
        have h0 := (f 0).isLt
        have h1 := (f 1).isLt
        have h2 := (f 2).isLt
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons]
        omega⟩
  left_inv := by
    rintro ⟨u, hu⟩
    have h := (gauge_toNat_le u r).1 hu
    by_cases hp : (u 0 + r) % 2 = 0
    · simp only [hp, dite_true]
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [xyz] <;> omega
    · simp only [hp, dite_false]
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [xyz] <;> omega
  right_inv := by
    rintro (f | f)
    · have h0 := (f 0).isLt
      have hp : ((![2 * (f 0 : ℤ) - r, (f 1 : ℤ) - f 0, (f 2 : ℤ) - f 0] : Fin 3 → ℤ) 0 + r) % 2 = 0 := by
        simp only [Matrix.cons_val_zero]
        omega
      simp only [hp, dite_true]
      congr 1
      funext i
      apply Fin.ext
      fin_cases i <;> simp [xyz] <;> omega
    · have h0 := (f 0).isLt
      have hp : ¬ ((![2 * (f 0 : ℤ) - r + 1, (f 1 : ℤ) - f 0, (f 2 : ℤ) - f 0] : Fin 3 → ℤ) 0 + r) % 2 = 0 := by
        simp only [Matrix.cons_val_zero]
        omega
      simp only [hp, dite_false]
      congr 1
      funext i
      apply Fin.ext
      fin_cases i <;> simp [xyz] <;> omega

theorem card_cube (r : ℕ) :
    Nat.card {u : Fin 3 → ℤ // (gauge u).toNat ≤ r} = (r + 1) ^ 3 + r ^ 3 := by
  rw [Nat.card_congr (cubeEquiv r)]
  simp [Nat.card_sum, Nat.card_eq_fintype_card, Fintype.card_fun]

/-- The σ-fixed points (0, t₀, t₁) of rE: (2⌊r/2⌋ + 1)². -/
def emb (t : Fin 2 → ℤ) : Fin 3 → ℤ := ![0, t 0, t 1]

theorem gauge_emb_le (t : Fin 2 → ℤ) (r : ℕ) :
    (gauge (emb t)).toNat ≤ r ↔ (-((r / 2 : ℕ) : ℤ) ≤ t 0 ∧ t 0 ≤ (r / 2 : ℕ)) ∧
      (-((r / 2 : ℕ) : ℤ) ≤ t 1 ∧ t 1 ≤ (r / 2 : ℕ)) := by
  rw [gauge_toNat_le]
  simp only [emb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  omega

def sqEquiv (r : ℕ) :
    {t : Fin 2 → ℤ // (gauge (emb t)).toNat ≤ r} ≃ (Fin 2 → Fin (2 * (r / 2) + 1)) where
  toFun t i := ⟨(t.1 i + (r / 2 : ℕ)).toNat, by
    have h := (gauge_emb_le t.1 r).1 t.2
    fin_cases i <;> simp <;> omega⟩
  invFun f := ⟨fun i => (f i : ℤ) - (r / 2 : ℕ), by
    rw [gauge_emb_le]
    have h0 := (f 0).isLt
    have h1 := (f 1).isLt
    omega⟩
  left_inv := by
    rintro ⟨t, ht⟩
    have h := (gauge_emb_le t r).1 ht
    apply Subtype.ext
    funext i
    fin_cases i <;> simp <;> omega
  right_inv := by
    intro f
    funext i
    apply Fin.ext
    simp

theorem card_sq (r : ℕ) :
    Nat.card {t : Fin 2 → ℤ // (gauge (emb t)).toNat ≤ r} = (2 * (r / 2) + 1) ^ 2 := by
  rw [Nat.card_congr (sqEquiv r)]
  simp [Nat.card_eq_fintype_card, Fintype.card_fun]

theorem finFib_le {S : Type} (d : S → ℕ) (h : ∀ r, Finite {s // d s ≤ r}) : FinFib d := by
  intro m
  haveI := h m
  exact Finite.of_injective (fun s : {s // d s = m} => (⟨s.1, s.2.le⟩ : {s // d s ≤ m}))
    (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))

theorem finFib_cube : FinFib (fun u : Fin 3 → ℤ => (gauge u).toNat) :=
  finFib_le _ fun r => Finite.of_equiv _ (cubeEquiv r).symm

theorem finFib_sq : FinFib (fun t : Fin 2 → ℤ => (gauge (emb t)).toNat) :=
  finFib_le _ fun r => Finite.of_equiv _ (sqEquiv r).symm

/-! ### The cube series as rational functions -/

/-- Multiplying by 1 − X^e is a difference operator on coefficients. -/
theorem mk_mul_one_sub (f : ℕ → ℤ) (e : ℕ) :
    PowerSeries.mk f * (1 - X ^ e) = PowerSeries.mk fun r => f r - if e ≤ r then f (r - e) else 0 := by
  apply PowerSeries.ext
  intro r
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]

theorem mk_eq_poly (f : ℕ → ℤ) (N : ℕ) (a : Fin N → ℤ)
    (h : ∀ r, f r = if hr : r < N then a ⟨r, hr⟩ else 0) :
    PowerSeries.mk f = ∑ k : Fin N, PowerSeries.C (a k) * X ^ (k : ℕ) := by
  apply PowerSeries.ext
  intro r
  rw [PowerSeries.coeff_mk, h, map_sum]
  simp only [PowerSeries.coeff_C_mul_X_pow]
  by_cases hr : r < N
  · rw [dif_pos hr, Finset.sum_eq_single ⟨r, hr⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro e
      exact hb (Fin.ext e.symm)
    · simp
  · rw [dif_neg hr]
    symm
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro e
    exact hr (e ▸ b.isLt)

theorem cube_series :
    gs (fun u : Fin 3 → ℤ => (gauge u).toNat) * (1 - X) ^ 3 =
      1 + 5 * X + 5 * X ^ 2 + X ^ 3 := by
  have hI : I 1 * (1 - X) = 1 := by simpa using I_mul 1 one_pos
  have h := gs_mul_I1 _ finFib_cube
  simp only [card_cube] at h
  calc gs (fun u : Fin 3 → ℤ => (gauge u).toNat) * (1 - X) ^ 3
      = (gs (fun u : Fin 3 → ℤ => (gauge u).toNat) * I 1) * (1 - X ^ 1) * (1 - X ^ 1) *
          (1 - X ^ 1) * (1 - X ^ 1) := by
        rw [pow_one]
        calc _ = gs (fun u : Fin 3 → ℤ => (gauge u).toNat) * (1 - X) ^ 3 * (I 1 * (1 - X)) := by
              rw [hI, mul_one]
          _ = _ := by ring
    _ = 1 + 5 * X + 5 * X ^ 2 + X ^ 3 := by
        rw [h, mk_mul_one_sub, mk_mul_one_sub, mk_mul_one_sub, mk_mul_one_sub]
        rw [mk_eq_poly _ 4 ![1, 5, 5, 1]]
        · simp [Fin.sum_univ_succ]
          ring
        · intro r
          rcases r with _ | _ | _ | _ | r
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · simp <;> push_cast <;> ring_nf <;> try (split_ifs <;> omega)

theorem sq_series :
    gs (fun t : Fin 2 → ℤ => (gauge (emb t)).toNat) * (1 - X ^ 2) ^ 2 =
      1 + 6 * X ^ 2 + X ^ 4 := by
  have hI : I 1 * (1 - X) = 1 := by simpa using I_mul 1 one_pos
  have h := gs_mul_I1 _ finFib_sq
  simp only [card_sq] at h
  calc gs (fun t : Fin 2 → ℤ => (gauge (emb t)).toNat) * (1 - X ^ 2) ^ 2
      = (gs (fun t : Fin 2 → ℤ => (gauge (emb t)).toNat) * I 1) * (1 - X ^ 1) * (1 - X ^ 2) *
          (1 - X ^ 2) := by
        calc _ = gs (fun t : Fin 2 → ℤ => (gauge (emb t)).toNat) * (1 - X ^ 2) ^ 2 *
              (I 1 * (1 - X)) := by rw [hI, mul_one]
          _ = _ := by ring
    _ = 1 + 6 * X ^ 2 + X ^ 4 := by
        rw [h, mk_mul_one_sub, mk_mul_one_sub, mk_mul_one_sub]
        rw [mk_eq_poly _ 5 ![1, 0, 6, 0, 1]]
        · simp [Fin.sum_univ_succ]
          ring
        · intro r
          rcases r with _ | _ | _ | _ | _ | r
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' r
            · have e5 : (2 * q + 5) / 2 = q + 2 := by omega
              have e4 : (2 * q + 4) / 2 = q + 2 := by omega
              have e3 : (2 * q + 3) / 2 = q + 1 := by omega
              have e2 : (2 * q + 2) / 2 = q + 1 := by omega
              have e1 : (2 * q + 1) / 2 = q := by omega
              have e0 : (2 * q) / 2 = q := by omega
              simp [e0, e1, e2, e3, e4, e5] <;> push_cast <;> ring_nf <;> try (split_ifs <;> omega)
            · have e5 : (2 * q + 6) / 2 = q + 3 := by omega
              have e4 : (2 * q + 5) / 2 = q + 2 := by omega
              have e3 : (2 * q + 4) / 2 = q + 2 := by omega
              have e2 : (2 * q + 3) / 2 = q + 1 := by omega
              have e1 : (2 * q + 2) / 2 = q + 1 := by omega
              have e0 : (2 * q + 1) / 2 = q := by omega
              simp [e0, e1, e2, e3, e4, e5] <;> push_cast <;> ring_nf <;> try (split_ifs <;> omega)

/-! ## The Ehrhart series of P -/

section Series
variable {n : ℕ} (w : Fin n → ℕ)

theorem fixedLatticePoints_eq (g : C2) (m : ℕ) :
    fixedLatticePoints (ρW n) (VW w) g m =
      {z | (CQ w (qv z) (ht z - gauge (cu z)) ∧ FixU g (cu z)) ∧ ht z = m} := by
  ext z
  change (toReal z ∈ (m : ℝ) • polytope (VW w) ∧ ρW n g *ᵥ z = z) ↔ _
  rw [mem_iff, fixed_iff]
  simp only [Set.mem_setOf_eq]
  tauto

/-- The fixed lattice points of the cone over P, parametrised by (fixed u) × (cone over Q). -/
def fullParam {SA : Type} (ψA : SA → Fin 3 → ℤ) (Fx : (Fin 3 → ℤ) → Prop)
    (hinj : Function.Injective ψA) (hmem : ∀ a, Fx (ψA a)) (hsurj : ∀ u, Fx u → ∃ a, ψA a = u)
    (hfin : FinFib fun a => (gauge (ψA a)).toNat) :
    Param (SA × SB n w) (Ix n → ℤ) (fun z => CQ w (qv z) (ht z - gauge (cu z)) ∧ Fx (cu z)) ht where
  ψ p := Sum.elim (ψA p.1) (Sum.elim (vOf w p.2) (fun _ => gauge (ψA p.1) + dB w p.2))
  d p := (gauge (ψA p.1)).toNat + dB w p.2
  inj := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have ha : ψA a = ψA a' := funext fun i => congrFun h (.inl i)
    have hv : vOf w b = vOf w b' := funext fun j => congrFun h (.inr (.inl j))
    have hs := congrFun h (.inr (.inr ()))
    simp only [Sum.elim_inr] at hs
    rw [ha] at hs
    have hs' : dB w b = dB w b' := by exact_mod_cast add_left_cancel hs
    rw [hinj ha, vOf_inj w hv hs']
  mem p := by
    refine ⟨?_, hmem p.1⟩
    change CQ w (vOf w p.2) (gauge (ψA p.1) + dB w p.2 - gauge (ψA p.1))
    rw [add_sub_cancel_left]
    exact vOf_mem w p.2
  surj z hz := by
    obtain ⟨hq, hf⟩ := hz
    obtain ⟨a, ha⟩ := hsurj _ hf
    obtain ⟨b, hb, hs⟩ := vOf_surj w _ _ hq
    refine ⟨(a, b), ?_⟩
    funext i
    rcases i with i | j | u
    · exact congrFun ha i
    · exact congrFun hb j
    · change gauge (ψA a) + (dB w b : ℤ) = ht z
      rw [hs, ha]
      ring
  deg p := by
    change gauge (ψA p.1) + (dB w p.2 : ℤ) = (((gauge (ψA p.1)).toNat + dB w p.2 : ℕ) : ℤ)
    push_cast
    rw [Int.toNat_of_nonneg (gauge_nonneg _)]
  fin := finFib_prod _ _ hfin (finFib_dB w)

theorem ehrhart_of_param (g : C2) {S : Type}
    (prm : Param S (Ix n → ℤ) (fun z => CQ w (qv z) (ht z - gauge (cu z)) ∧ FixU g (cu z)) ht) :
    ehrhartSeries (ρW n) (VW w) g = gs prm.d := by
  apply PowerSeries.ext
  intro m
  simp only [ehrhartSeries, gs, PowerSeries.coeff_mk]
  rw [fixedLatticePoints_eq, prm.ncard]

def param1 :=
  fullParam w (SA := Fin 3 → ℤ) id (FixU 1) Function.injective_id (fun _ => Or.inl rfl)
    (fun u _ => ⟨u, rfl⟩) finFib_cube

theorem emb_inj : Function.Injective emb := by
  intro t t' h
  funext i
  fin_cases i
  · exact congrFun h 1
  · exact congrFun h 2

def paramσ :=
  fullParam w (SA := Fin 2 → ℤ) emb (FixU σ) emb_inj (fun _ => Or.inr rfl)
    (fun u hu => by
      rcases hu with h | h
      · exact absurd h σ_ne_one
      · refine ⟨![u 1, u 2], ?_⟩
        funext i
        fin_cases i
        · exact h.symm
        · rfl
        · rfl)
    finFib_sq

/-- h*_Q = Σ_{k<W} X^{htk k}. -/
noncomputable def HQ : PowerSeries ℤ := ∑ k : Fin (Wt w), (X : PowerSeries ℤ) ^ htk w k

theorem ehrhart_one :
    ehrhartSeries (ρW n) (VW w) 1 =
      gs (fun u : Fin 3 → ℤ => (gauge u).toNat) * (HQ w * (I 1 * I 1 ^ n)) := by
  rw [ehrhart_of_param w 1 (param1 w)]
  exact (gs_prod _ _ finFib_cube (finFib_dB w)).trans (by rw [gs_dB]; rfl)

theorem ehrhart_σ :
    ehrhartSeries (ρW n) (VW w) σ =
      gs (fun t : Fin 2 → ℤ => (gauge (emb t)).toNat) * (HQ w * (I 1 * I 1 ^ n)) := by
  rw [ehrhart_of_param w σ (paramσ w)]
  exact (gs_prod _ _ finFib_sq (finFib_dB w)).trans (by rw [gs_dB]; rfl)

/-! ### Determinants -/

theorem card_Ix : Fintype.card (Ix n) = n + 4 := by
  simp [Fintype.card_sum]
  ring

theorem charpolyRev_S3 : S3.charpolyRev = (1 + Polynomial.X) * (1 - Polynomial.X) ^ 2 := by
  simp +decide [S3, Matrix.charpolyRev, Matrix.det_fin_three, Matrix.one_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  ring

theorem charpolyRev_one' : (ρW n 1).charpolyRev = (1 - Polynomial.X) ^ (n + 4) := by
  rw [ρW_one, charpolyRev_one, card_Ix]

theorem charpolyRev_σ' :
    (ρW n σ).charpolyRev = (1 + Polynomial.X) * (1 - Polynomial.X) ^ 2 * (1 - Polynomial.X) ^ (n + 1) := by
  rw [ρW_σ, Sσ, charpolyRev_fromBlocks_diag, charpolyRev_S3, charpolyRev_one]
  simp [Fintype.card_sum]

/-! ### φ[t] -/

theorem I_pow_mul : (I 1 * I 1 ^ n) * (1 - X : PowerSeries ℤ) ^ (n + 1) = 1 := by
  have hI : I 1 * (1 - X) = 1 := by simpa using I_mul 1 one_pos
  rw [← pow_succ', ← mul_pow, hI, one_pow]

/-- φ[t](1) = (1 + 5t + 5t² + t³) · h*_Q(t). -/
theorem phi_one : phiSeries (ρW n) (VW w) 1 = (1 + 5 * X + 5 * X ^ 2 + X ^ 3) * HQ w := by
  rw [phiSeries, ehrhart_one, charpolyRev_one']
  simp only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
  calc _ = (gs (fun u : Fin 3 → ℤ => (gauge u).toNat) * (1 - X) ^ 3) * HQ w *
        ((I 1 * I 1 ^ n) * (1 - X) ^ (n + 1)) := by
        rw [show n + 4 = 3 + (n + 1) by omega, pow_add]
        ring
    _ = _ := by rw [I_pow_mul, cube_series, mul_one]

/-- (1 + t) · φ[t](σ) = (1 + 6t² + t⁴) · h*_Q(t). -/
theorem phi_σ : (1 + X) * phiSeries (ρW n) (VW w) σ = (1 + 6 * X ^ 2 + X ^ 4) * HQ w := by
  rw [phiSeries, ehrhart_σ, charpolyRev_σ']
  simp only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X,
    Polynomial.coe_mul, Polynomial.coe_add]
  calc _ = (gs (fun t : Fin 2 → ℤ => (gauge (emb t)).toNat) * (1 - X ^ 2) ^ 2) * HQ w *
        ((I 1 * I 1 ^ n) * (1 - X) ^ (n + 1)) := by ring
    _ = _ := by rw [I_pow_mul, sq_series, mul_one]

end Series

end Stapledon124
