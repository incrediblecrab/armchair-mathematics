```lean
open scoped BigOperators
open ArithmeticFunction

theorem bd_abs_mu_primitive {a b : ℕ} (hs : Squarefree (a*b)) :
    |(moebius a : ℝ) * (moebius b : ℝ)| = 1 := by
  have hc : a.Coprime b := by
    have hg := hs (Nat.gcd a b)
      (Nat.mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
    simpa [Nat.Coprime] using hg
  rw [← Int.cast_mul, ← isMultiplicative_moebius.map_mul_of_coprime hc]
  have h : |moebius (a*b)| = 1 := by
    first
    | rw [moebius_apply_of_squarefree hs]; simp [abs_pow]
    | simp [moebius, hs, abs_pow]
    | exact?
  exact_mod_cast h

noncomputable def bdShellWeight (k n : ℕ) : ℝ :=
  (1-1/(n:ℝ)^2)^k / (n:ℝ)^2

theorem bd_shell_weight_uniform {k n T : ℕ} (hn : 0 < n) (hT : n ≤ T)
    (hk : 2*k ≤ n^2) :
    1/(2*(T:ℝ)^2) ≤ bdShellWeight k n := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn2 := pow_pos hn0 2
  have hT' : (n:ℝ) ≤ T := by exact_mod_cast hT
  let u := 1/(n:ℝ)^2
  have hu : u ≤ 1 := (div_le_one hn2).2 (one_le_pow₀ hn1)
  have hpow (j : ℕ) : 1 - (j:ℝ)*u ≤ (1-u)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu))
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sq_nonneg u)]
  have hku : (k:ℝ)*u ≤ 1/2 := by
    dsimp only [u]
    rw [mul_one_div, div_le_iff₀ hn2]
    linarith only [show 2*(k:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hk]
  calc
    _ = (1/2)/(T:ℝ)^2 := by rw [div_div]
    _ ≤ (1/2)/(n:ℝ)^2 := div_le_div_of_nonneg_left (by norm_num) hn2
      (pow_le_pow_left₀ hn0.le hT' 2)
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hpow k, hku]) hn2.le

theorem bd_primitive_abs_obstruction (L : ℕ) (hL : 0 < L)
    (hcount : 86400*(L:ℝ)^2 ≤
      ((((Finset.Ioc (2*L) (21600*L)) ×ˢ (Finset.Ioc (2*L) (21600*L))).filter
        (fun p : ℕ × ℕ => Squarefree (p.1*p.2))).card : ℝ)) :
    (1:ℝ)/21600^3 ≤
      ∑ j ∈ Finset.range (L^2),
        ∑ p ∈ (((Finset.Ioc (2*L) (21600*L)) ×ˢ (Finset.Ioc (2*L) (21600*L))).filter
          (fun p : ℕ × ℕ => Squarefree (p.1*p.2))),
          |(moebius p.1 : ℝ)*(moebius p.2 : ℝ)| *
            bdShellWeight (L^2+j) p.1 * bdShellWeight (L^2+j) p.2 := by
  classical
  let V := Finset.Ioc (2*L) (21600*L)
  let G := (V ×ˢ V).filter (fun p : ℕ × ℕ => Squarefree (p.1*p.2))
  let t : ℝ := 1/(2*(21600*(L:ℝ))^2)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  change 86400*(L:ℝ)^2 ≤ (G.card:ℝ) at hcount
  have hrow (j : ℕ) (hj : j ∈ Finset.range (L^2)) (n : ℕ) (hn : n ∈ V) :
      t ≤ bdShellWeight (L^2+j) n := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hn
    have hj' := Finset.mem_range.mp hj
    have hs := Nat.pow_le_pow_left (Nat.le_of_lt hlo) 2
    have hk : 2*(L^2+j) ≤ n^2 := by nlinarith only [hj',hs]
    simpa only [t, Nat.cast_mul, Nat.cast_ofNat] using
      bd_shell_weight_uniform (by omega : 0 < n) hhi hk
  have hterm (j : ℕ) (hj : j ∈ Finset.range (L^2)) (p : ℕ × ℕ) (hp : p ∈ G) :
      t^2 ≤ |(moebius p.1 : ℝ)*(moebius p.2 : ℝ)| *
        bdShellWeight (L^2+j) p.1 * bdShellWeight (L^2+j) p.2 := by
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    rw [bd_abs_mu_primitive hs, one_mul, pow_two]
    exact mul_le_mul (hrow j hj _ ha) (hrow j hj _ hb) ht (ht.trans (hrow j hj _ ha))
  calc
    _ = (L:ℝ)^2 * ((86400*(L:ℝ)^2)*t^2) := by
      dsimp only [t]
      field_simp [hl.ne'] <;> ring
    _ ≤ (L:ℝ)^2 * ((G.card:ℝ)*t^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcount (sq_nonneg t)) (sq_nonneg _)
    _ = ∑ _j ∈ Finset.range (L^2), ∑ _p ∈ G, t^2 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (hterm j hj))
```
