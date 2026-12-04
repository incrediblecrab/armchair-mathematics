```lean
namespace BatchDeletion

open scoped BigOperators

noncomputable def potential (d : ℝ) : ℝ :=
  Real.log (Real.exp 2 + d) / (Real.exp 2 + d)

noncomputable def price (d : ℝ) : ℝ :=
  (Real.log (Real.exp 2 + d) - 1) / (Real.exp 2 + d)^2

noncomputable def vertexCost (d : ℝ) : ℝ :=
  (Real.exp 2 * Real.log (Real.exp 2 + d) + d) / (Real.exp 2 + d)^2

noncomputable def rebate (d b : ℝ) : ℝ :=
  (Real.log (Real.exp 2 + (d - b)) - 2) * b^2 /
    ((Real.exp 2 + d)^2 * (Real.exp 2 + (d - b)))

private theorem log_step {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    Real.log x / x + (Real.log x - 1) / x^2 * (x - y) +
      (Real.log y - 2) * (x - y)^2 / (x^2 * y) ≤ Real.log y / y := by
  have hx := hy.trans_le hyx
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have h' : (Real.log x - Real.log y + 1) * y ≤ x :=
    (le_div_iff₀ hy).mp (by linarith)
  apply sub_nonneg.mp
  have he :
      Real.log y / y - (Real.log x / x + (Real.log x - 1) / x^2 * (x - y) +
        (Real.log y - 2) * (x - y)^2 / (x^2 * y)) =
      (2*x - y) * ((x-y) - y * (Real.log x - Real.log y)) / (x^2 * y) := by
    field_simp [hx.ne', hy.ne']
    ring
  rw [he]
  exact div_nonneg (mul_nonneg (by linarith) (by nlinarith only [h'])) (by positivity)

private theorem swap_ends {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → V → ℝ) :
    (∑ v, ∑ u ∈ G.neighborFinset v, f v u) =
      ∑ v, ∑ u ∈ G.neighborFinset v, f u v := by
  classical
  have hn (v : V) :
      G.neighborFinset v = Finset.univ.filter (fun u => G.Adj v u) := by
    ext u
    simp
  simp_rw [hn, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : G.Adj v u
  · simp [h, h.symm]
  · have h' : ¬ G.Adj u v := fun e => h e.symm
    simp [h, h']

theorem logarithmic_batch_deletion {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V → ℝ) (hz₀ : ∀ v, 0 ≤ z v) (hz₁ : ∀ v, z v ≤ 1) :
    let d : V → ℝ := fun v => ((G.neighborFinset v).card : ℝ)
    let b : V → ℝ := fun v => ∑ u ∈ G.neighborFinset v, z u
    let s : V → ℝ := fun v => price (d v)
    (∑ v : V, (potential (d v) - (1 - z v) * potential (d v - b v) +
      (1 - z v) * rebate (d v) (b v))) +
      (∑ v : V, ∑ u ∈ G.neighborFinset v, (s v - s u) * (z u - z v)) / 2 ≤
      ∑ v : V, z v * (vertexCost (d v) + s v * b v) := by
  classical
  let d : V → ℝ := fun v => ((G.neighborFinset v).card : ℝ)
  let b : V → ℝ := fun v => ∑ u ∈ G.neighborFinset v, z u
  let s : V → ℝ := fun v => price (d v)
  change (∑ v : V, (potential (d v) - (1 - z v) * potential (d v - b v) +
      (1 - z v) * rebate (d v) (b v))) +
      (∑ v : V, ∑ u ∈ G.neighborFinset v, (s v - s u) * (z u - z v)) / 2 ≤
      ∑ v : V, z v * (vertexCost (d v) + s v * b v)
  have hd (v : V) : 0 ≤ d v := by dsimp [d]; positivity
  have hb₀ (v : V) : 0 ≤ b v := Finset.sum_nonneg (fun u _ => hz₀ u)
  have hb₁ (v : V) : b v ≤ d v := by
    calc
      b v ≤ ∑ _u ∈ G.neighborFinset v, (1 : ℝ) :=
        Finset.sum_le_sum fun u _ => hz₁ u
      _ = d v := by simp [d]
  have ht (v : V) :
      potential (d v) + s v * b v + rebate (d v) (b v) ≤
        potential (d v - b v) := by
    have hy : 0 < Real.exp 2 + (d v - b v) :=
      add_pos_of_pos_of_nonneg (Real.exp_pos _) (sub_nonneg.mpr (hb₁ v))
    have hxy : Real.exp 2 + (d v - b v) ≤ Real.exp 2 + d v := by
      linarith [hb₀ v]
    have he : Real.exp 2 + d v - (Real.exp 2 + (d v - b v)) = b v := by ring
    simpa only [potential, s, price, rebate, he] using log_step hy hxy
  have hcost (v : V) : potential (d v) - s v * d v = vertexCost (d v) := by
    have hx : 0 < Real.exp 2 + d v := add_pos_of_pos_of_nonneg (Real.exp_pos _) (hd v)
    dsimp only [potential, s, price, vertexCost]
    field_simp [hx.ne']
    ring
  let m := fun v u : V => s v * (z u - z v)
  have hm (v u : V) : (s v - s u) * (z u - z v) = m v u + m u v := by
    dsimp [m]
    ring
  have hrow (v : V) :
      (∑ u ∈ G.neighborFinset v, m v u) = s v * (b v - d v * z v) := by
    dsimp only [m, b, d]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hc :
      (∑ v : V, ∑ u ∈ G.neighborFinset v, (s v - s u) * (z u - z v)) / 2 =
        ∑ v : V, s v * (b v - d v * z v) := by
    calc
      _ = ((∑ v : V, ∑ u ∈ G.neighborFinset v, m v u) +
          (∑ v : V, ∑ u ∈ G.neighborFinset v, m u v)) / 2 := by
            simp_rw [hm, Finset.sum_add_distrib]
      _ = _ := by
        rw [← swap_ends G m]
        simp_rw [hrow]
        ring
  rw [hc, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  rw [← hcost v]
  have h := mul_le_mul_of_nonneg_left (ht v) (sub_nonneg.mpr (hz₁ v))
  nlinarith only [h]

private theorem price_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    price b ≤ price a := by
  let x := Real.exp 2 + a
  let y := Real.exp 2 + b
  have hx : 0 < x := add_pos_of_pos_of_nonneg (Real.exp_pos _) ha
  have hxy : x ≤ y := by dsimp [x, y]; linarith
  have hy := hx.trans_le hxy
  have hlx : 2 ≤ Real.log x := calc
    (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right ha)
  have hl := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hl
  have hh : (Real.log y - Real.log x + 1) * x ≤ y :=
    (le_div_iff₀ hx).mp (by linarith)
  have hdiff : 0 ≤ y^2 - x^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hx.le hxy 2)
  change (Real.log y - 1) / y^2 ≤ (Real.log x - 1) / x^2
  rw [div_le_div_iff₀ (by positivity : 0 < y^2) (by positivity : 0 < x^2)]
  nlinarith only [mul_le_mul_of_nonneg_right hh hx.le,
    mul_nonneg (sub_nonneg.mpr hxy) hy.le, mul_nonneg hdiff (sub_nonneg.mpr hlx)]

theorem batch_family_budget {V X : Type} [Fintype V] [Fintype X] [DecidableEq X]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : V → Finset X)
    (hord : ∀ v u, G.Adj v u → (G.neighborFinset v).card ≤ (G.neighborFinset u).card →
      (C v).card ≤ (C u).card) :
    let d : V → ℝ := fun v => ((G.neighborFinset v).card : ℝ)
    let z : X → V → ℝ := fun x v => if x ∈ C v then 1 else 0
    let b : X → V → ℝ := fun x v => ∑ u ∈ G.neighborFinset v, z x u
    (∑ x : X, ∑ v : V, (potential (d v) - (1-z x v) * potential (d v-b x v) +
      (1-z x v) * rebate (d v) (b x v))) ≤
      ∑ v : V, (((C v).card : ℝ) * vertexCost (d v) +
        price (d v) * ∑ u ∈ G.neighborFinset v, ((C v ∩ C u).card : ℝ)) := by
  classical
  let d : V → ℝ := fun v => ((G.neighborFinset v).card : ℝ)
  let z : X → V → ℝ := fun x v => if x ∈ C v then 1 else 0
  let b : X → V → ℝ := fun x v => ∑ u ∈ G.neighborFinset v, z x u
  let L := fun (x : X) (v : V) =>
    potential (d v) - (1-z x v) * potential (d v-b x v) +
      (1-z x v) * rebate (d v) (b x v)
  let K := fun (x : X) (v u : V) => (price (d v) - price (d u)) * (z x u - z x v)
  let R := fun (x : X) (v : V) => z x v * (vertexCost (d v) + price (d v) * b x v)
  change (∑ x : X, ∑ v : V, L x v) ≤ _
  have count (S : Finset X) :
      (∑ x : X, if x ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
    rw [← Finset.sum_filter] <;> simp
  have hz (v : V) : (∑ x : X, z x v) = ((C v).card : ℝ) := count (C v)
  have hpair (v u : V) :
      (∑ x : X, z x v * z x u) = ((C v ∩ C u).card : ℝ) := by
    rw [← count (C v ∩ C u)]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hv : x ∈ C v <;> by_cases hu : x ∈ C u <;> simp [z, hv, hu]
  have hd (v : V) : 0 ≤ d v := by dsimp [d]; positivity
  have hk (v u : V) (hu : u ∈ G.neighborFinset v) : 0 ≤ ∑ x : X, K x v u := by
    have ha : G.Adj v u := by simpa using hu
    dsimp only [K]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hz, hz]
    rcases le_total (G.neighborFinset v).card (G.neighborFinset u).card with h | h
    · have h' : d v ≤ d u := by dsimp [d]; exact_mod_cast h
      have hh : ((C v).card : ℝ) ≤ (C u).card := by exact_mod_cast hord v u ha h
      exact mul_nonneg (sub_nonneg.mpr (price_antitone (hd v) h')) (sub_nonneg.mpr hh)
    · have h' : d u ≤ d v := by dsimp [d]; exact_mod_cast h
      have hh : ((C u).card : ℝ) ≤ (C v).card := by exact_mod_cast hord u v ha.symm h
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (price_antitone (hd u) h'))
        (sub_nonpos.mpr hh)
  have hcorr : 0 ≤ ∑ x : X, (∑ v : V, ∑ u ∈ G.neighborFinset v, K x v u) / 2 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    apply mul_nonneg _ (by norm_num)
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro v _
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg (fun u hu => hk v u hu)
  have hr (v : V) : (∑ x : X, R x v) =
      ((C v).card : ℝ) * vertexCost (d v) +
      price (d v) * ∑ u ∈ G.neighborFinset v, ((C v ∩ C u).card : ℝ) := by
    dsimp only [R]
    rw [show (∑ x : X, z x v * (vertexCost (d v) + price (d v) * b x v)) =
        (∑ x : X, z x v * vertexCost (d v)) +
          ∑ x : X, z x v * (price (d v) * b x v) by
            simp_rw [mul_add, Finset.sum_add_distrib],
      ← Finset.sum_mul, hz]
    congr 1
    calc
      _ = price (d v) * ∑ x : X, ∑ u ∈ G.neighborFinset v, z x v * z x u := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.mul_sum]
        dsimp only [b]
        ring
      _ = price (d v) * ∑ u ∈ G.neighborFinset v, ∑ x : X, z x v * z x u := by
        congr 1
        exact Finset.sum_comm
      _ = _ := by simp_rw [hpair]
  have h (x : X) : (∑ v : V, L x v) +
      (∑ v : V, ∑ u ∈ G.neighborFinset v, K x v u) / 2 ≤ ∑ v : V, R x v :=
    logarithmic_batch_deletion G (z x)
      (fun v => by dsimp only [z]; split <;> norm_num)
      (fun v => by dsimp only [z]; split <;> norm_num)
  calc
    (∑ x : X, ∑ v : V, L x v) ≤ (∑ x : X, ∑ v : V, L x v) +
        ∑ x : X, (∑ v : V, ∑ u ∈ G.neighborFinset v, K x v u) / 2 :=
      le_add_of_nonneg_right hcorr
    _ = ∑ x : X, ((∑ v : V, L x v) +
        (∑ v : V, ∑ u ∈ G.neighborFinset v, K x v u) / 2) := Finset.sum_add_distrib.symm
    _ ≤ ∑ x : X, ∑ v : V, R x v := Finset.sum_le_sum (fun x _ => h x)
    _ = ∑ v : V, _ := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun v _ => hr v)

private theorem root_overhead {d : ℝ} (hd : 0 ≤ d) :
    (d+1) * vertexCost d + price d * (2*d) ≤ 3 := by
  let A := Real.exp 2
  have ha : 0 < A := Real.exp_pos _
  have ha₂ : 2 ≤ A := by
    dsimp [A]
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx := add_pos_of_pos_of_nonneg ha hd
  have hA : Real.log A = 2 := Real.log_exp _
  have h₂ : 2 ≤ Real.log (A+d) := by
    rw [← hA]
    exact Real.log_le_log ha (le_add_of_nonneg_right hd)
  have hl := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne', hA] at hl
  have hh : (Real.log (A+d)-1)*A ≤ A+d := (le_div_iff₀ ha).mp (by linarith)
  have hl₀ : 0 ≤ Real.log (A+d)-1 := by linarith
  have hs : 0 ≤ price d := div_nonneg hl₀ (sq_nonneg _)
  have hv : 0 ≤ vertexCost d :=
    div_nonneg (add_nonneg (mul_nonneg ha.le (by linarith : 0 ≤ Real.log (A+d))) hd) (sq_nonneg _)
  calc
    _ ≤ (A+d)*vertexCost d + price d*(2*(A+d)) :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith) hv)
        (mul_le_mul_of_nonneg_left (by linarith) hs)
    _ = (A*Real.log (A+d)+d+2*(Real.log (A+d)-1))/(A+d) := by
      change (A+d)*((A*Real.log (A+d)+d)/(A+d)^2) +
        ((Real.log (A+d)-1)/(A+d)^2)*(2*(A+d)) = _
      field_simp [hx.ne']
      <;> ring
    _ ≤ 3 := (div_le_iff₀ hx).mpr (by
      nlinarith only [hh, mul_nonneg (sub_nonneg.mpr ha₂) hl₀])

noncomputable def logMass {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  ∑ v ∈ S, potential ((G.neighborFinset v ∩ S).card : ℝ)

/-- The only unbounded charge in the mean cost of taking a single root
is its graph's degree-weighted triangle count. Degrees in the residual
potential are recomputed, not inherited. -/
theorem closed_root_log_budget {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ x : V, (logMass G Finset.univ -
      logMass G (Finset.univ \ insert x (G.neighborFinset x)))) ≤
    3 * (Fintype.card V : ℝ) +
      ∑ v : V, price ((G.neighborFinset v).card : ℝ) *
        ∑ u ∈ G.neighborFinset v, ((G.neighborFinset v ∩ G.neighborFinset u).card : ℝ) := by
  classical
  let N := G.neighborFinset
  let C := fun v : V => insert v (N v)
  let d := fun v : V => ((N v).card : ℝ)
  let z := fun x v : V => if x ∈ C v then (1 : ℝ) else 0
  let b := fun x v : V => ∑ u ∈ N v, z x u
  have mem_swap (x v : V) : x ∈ C v ↔ v ∈ C x := by
    simp only [C, N, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    exact or_congr eq_comm ⟨fun h => h.symm, fun h => h.symm⟩
  have hc (v : V) : (C v).card = (N v).card + 1 := by simp [C, N]
  have hbudget := batch_family_budget G C (by
    intro v u _ h
    rw [hc, hc]
    exact Nat.add_le_add_right h 1)
  have hrem (x v : V) :
      d v - b x v = ((N v ∩ (Finset.univ \ C x)).card : ℝ) := by
    have he : (N v).filter (fun u => x ∉ C u) = N v ∩ (Finset.univ \ C x) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      rw [mem_swap x u]
    calc
      _ = ∑ u ∈ N v, (1-z x u) := by simp [Finset.sum_sub_distrib, d, b]
      _ = ∑ u ∈ N v, if x ∉ C u then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases h : x ∈ C u <;> simp [z, h]
      _ = _ := by rw [← Finset.sum_filter, he]; simp
  have hres (x : V) : logMass G (Finset.univ \ C x) =
      ∑ v : V, (1-z x v)*potential (d v-b x v) := by
    change (∑ v ∈ Finset.univ \ C x, potential ((N v ∩ (Finset.univ \ C x)).card : ℝ)) = _
    simp_rw [← hrem x]
    have he : Finset.univ \ C x = Finset.univ.filter (fun v => x ∉ C v) := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter]
      rw [mem_swap x v]
    rw [he, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : x ∈ C v <;> simp [z, h]
  have huniv : logMass G Finset.univ = ∑ v : V, potential (d v) := by simp [logMass, d, N]
  have hreb (x v : V) : 0 ≤ rebate (d v) (b x v) := by
    have h₀ : 0 ≤ d v-b x v := by rw [hrem]; positivity
    have hy := add_pos_of_pos_of_nonneg (Real.exp_pos (2 : ℝ)) h₀
    have hl : 2 ≤ Real.log (Real.exp 2 + (d v-b x v)) := calc
      (2:ℝ) = Real.log (Real.exp 2) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right h₀)
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) hy.le)
  have hp (v u : V) (hu : u ∈ N v) :
      ((C v ∩ C u).card : ℝ) = ((N v ∩ N u).card : ℝ) + 2 := by
    have ha : G.Adj v u := by simpa [N] using hu
    have hne : v ≠ u := by rintro rfl; simpa using ha
    have he : C v ∩ C u = insert v (insert u (N v ∩ N u)) := by
      ext y
      by_cases hy : y = v
      · subst y
        simp [C, N, ha, ha.symm]
      by_cases hy' : y = u
      · subst y
        simp [C, N, ha, ha.symm]
      simp [C, hy, hy']
    have hv' : v ∉ insert u (N v ∩ N u) := by simp [hne, N]
    have hu' : u ∉ N v ∩ N u := by simp [N]
    have hi (a : V) (s : Finset V) (h : a ∉ s) : (insert a s).card = s.card + 1 := by simp [h]
    rw [he, hi _ _ hv', hi _ _ hu']
    push_cast
    ring
  have hpairs (v : V) : (∑ u ∈ N v, ((C v ∩ C u).card : ℝ)) =
      (∑ u ∈ N v, ((N v ∩ N u).card : ℝ)) + 2*d v := by
    calc
      _ = ∑ u ∈ N v, (((N v ∩ N u).card : ℝ) + 2) := Finset.sum_congr rfl (hp v)
      _ = _ := by simp [Finset.sum_add_distrib, d, mul_comm]
  change (∑ x : V, (logMass G Finset.univ - logMass G (Finset.univ \ C x))) ≤ _
  calc
    _ ≤ ∑ x : V, ∑ v : V, (potential (d v) - (1-z x v)*potential (d v-b x v) +
        (1-z x v)*rebate (d v) (b x v)) := by
      apply Finset.sum_le_sum
      intro x _
      rw [huniv, hres, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro v _
      exact le_add_of_nonneg_right (mul_nonneg
        (by by_cases h : x ∈ C v <;> simp [z, h]) (hreb x v))
    _ ≤ ∑ v : V, (((C v).card : ℝ)*vertexCost (d v) +
        price (d v)*(∑ u ∈ N v, ((C v ∩ C u).card : ℝ))) := hbudget
    _ ≤ ∑ v : V, (3 + price (d v)*(∑ u ∈ N v, ((N v ∩ N u).card : ℝ))) := by
      apply Finset.sum_le_sum
      intro v _
      have hcc : ((C v).card : ℝ) = d v+1 := by rw [hc]; simp [d]
      have hd : 0 ≤ d v := by dsimp [d]; positivity
      rw [hcc, hpairs]
      linarith only [root_overhead hd]
    _ = _ := by simp [Finset.sum_add_distrib, d, N, mul_comm]

end BatchDeletion
```
