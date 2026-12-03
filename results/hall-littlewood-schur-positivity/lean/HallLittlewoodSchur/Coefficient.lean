import HallLittlewoodSchur.Statement

/-!
# The coefficient of s_(6,6,6,4,4,4)

The defining identity Δ · P_λ(x; s) = Alt(x^λ ∏_{i<j} (x_i − s x_j)) and Δ · s_μ = Alt(x^{μ+δ});
the coefficient functional `Cf` (the coefficient of x^{(11,10,9,6,5,4)} in Alt(x^v)) with its
alternating properties; a bubble-sort evaluation of `Cf` proved sound (`altEval_spec`); the
expansion of x^λ ∏_{i<j} (x_i + t x_j) over the 2¹⁵ choices of factors; and `coeff_target`: the t¹¹
coefficient of the coefficient of x^{(11,10,9,6,5,4)} in Alt(x^λ ∏_{i<j} (x_i + t x_j)) is −1, for
λ = (10, 8, 6, 4, 2, 0). The only kernel computation is `altEval_sum`, over the 1365 sets of
eleven pairs.
-/

namespace HallLittlewoodSchur

open MvPolynomial Finset Equiv

/-! ### The defining identity Δ · P = Alt(x^λ ∏_{i<j} (x_i − s x_j)) -/

theorem vdm_ne_zero (n : ℕ) : vdm n ≠ 0 := by
  unfold vdm
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_Ioi] at hj
  exact sub_ne_zero.mpr (fun h => (ne_of_lt hj) (X_injective h))

theorem ι_vdm_ne_zero (n : ℕ) : ι (vdm n) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (vdm_ne_zero n)

/-- ∏_{i<j} (v_{σ i} − v_{σ j}) = sign σ · ∏_{i<j} (v_i − v_j), via the Vandermonde determinant. -/
theorem prod_pairs_comp {A : Type*} [CommRing A] {n : ℕ} (v : Fin n → A) (σ : Perm (Fin n)) :
    ∏ i, ∏ j ∈ Ioi i, (v (σ i) - v (σ j)) =
      ((Perm.sign σ : ℤ) : A) * ∏ i, ∏ j ∈ Ioi i, (v i - v j) := by
  have key : ∀ w : Fin n → A, ∏ i, ∏ j ∈ Ioi i, (w i - w j) =
      (∏ i : Fin n, ∏ _j ∈ Ioi i, (-1 : A)) * (Matrix.vandermonde w).det := by
    intro w
    rw [Matrix.det_vandermonde, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => by ring)
  have hv : Matrix.vandermonde (fun i => v (σ i)) = (Matrix.vandermonde v).submatrix σ id := by
    ext i j
    simp [Matrix.vandermonde_apply]
  rw [key (fun i => v (σ i)), key v, hv, Matrix.det_permute]
  ring

theorem rename_vdm {n : ℕ} (σ : Perm (Fin n)) :
    ∏ i, ∏ j ∈ Ioi i, ((X (σ i) : Poly n) - X (σ j)) = ((Perm.sign σ : ℤ) : Poly n) * vdm n :=
  prod_pairs_comp (fun i => (X i : Poly n)) σ

theorem sign_mul_self_cast {K : Type*} [CommRing K] {n : ℕ} (σ : Perm (Fin n)) :
    ((Perm.sign σ : ℤ) : K) * ((Perm.sign σ : ℤ) : K) = 1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]

/-- Δ · P_λ(x; s) = Alt(x^λ ∏_{i<j} (x_i − s x_j)). -/
theorem vdm_mul_P {n : ℕ} (lam : Fin n → ℕ) (s : Polynomial ℤ) :
    ι (vdm n) * P lam s = ι (alt (xpow lam * ∏ i, ∏ j ∈ Ioi i, (X i - C s * X j))) := by
  have hv := ι_vdm_ne_zero n
  unfold P alt
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Finset.prod_div_distrib, ← map_prod]
  rw [rename_vdm σ]
  have hr : rename σ (xpow lam * ∏ i, ∏ j ∈ Ioi i, ((X i : Poly n) - C s * X j)) =
      (∏ i, X (σ i) ^ lam i) * ∏ i, ∏ j ∈ Ioi i, (X (σ i) - C s * X (σ j)) := by
    simp [xpow, map_prod, rename_X, rename_C]
  rw [hr]
  have hinv : ((Perm.sign σ : ℤ) : RatFn n)⁻¹ = ((Perm.sign σ : ℤ) : RatFn n) := by
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  simp only [map_mul, map_intCast]
  rw [div_eq_mul_inv, mul_inv, hinv]
  field_simp

theorem vdm_mul_schur {n : ℕ} (μ : Fin n → ℕ) :
    ι (vdm n) * schur μ = ι (alt (xpow (μ + δ n))) := by
  unfold schur
  field_simp [ι_vdm_ne_zero n]

/-! ### The coefficient functional at the exponent m₀ = (11, 10, 9, 6, 5, 4) -/

/-- m₀ = μ₀ + δ with μ₀ = (6, 6, 6, 4, 4, 4). -/
def m0 : Fin 6 → ℕ := ![11, 10, 9, 6, 5, 4]

/-- The coefficient of x^{m₀} in Alt(x^v): Σ_σ sign σ [v = m₀ ∘ σ]. -/
noncomputable def Cf (v : Fin 6 → ℕ) : ℤ :=
  ∑ σ : Perm (Fin 6), if (∀ j, v j = m0 (σ j)) then (Perm.sign σ : ℤ) else 0

theorem m0_injective : Function.Injective m0 := by decide

theorem m0_strictAnti : StrictAnti m0 := by
  intro a b h
  revert a b
  decide

theorem Cf_swap (v : Fin 6 → ℕ) (a b : Fin 6) (hab : a ≠ b) :
    Cf (v ∘ swap a b) = - Cf v := by
  unfold Cf
  rw [← Equiv.sum_comp (Equiv.mulRight (swap a b)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  have hiff : (∀ j, (v ∘ swap a b) j = m0 ((Equiv.mulRight (swap a b) τ) j)) ↔
      ∀ j, v j = m0 (τ j) := by
    constructor
    · intro h j
      have := h (swap a b j)
      simpa [Equiv.coe_mulRight, Perm.coe_mul, Function.comp_apply, swap_apply_self] using this
    · intro h j
      simpa [Equiv.coe_mulRight, Perm.coe_mul, Function.comp_apply] using h (swap a b j)
  rw [if_congr hiff rfl rfl]
  simp only [Equiv.coe_mulRight, Perm.sign_mul, Perm.sign_swap hab]
  split_ifs <;> simp

theorem Cf_eq_zero_of_eq (v : Fin 6 → ℕ) (a b : Fin 6) (hab : a ≠ b) (h : v a = v b) :
    Cf v = 0 := by
  have hv : v ∘ swap a b = v := by
    funext j
    simp only [Function.comp_apply, swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h]
    · rw [h2, h]
    · rfl
  have := Cf_swap v a b hab
  rw [hv] at this
  omega

theorem Cf_m0 : Cf m0 = 1 := by
  unfold Cf
  rw [Finset.sum_eq_single (1 : Perm (Fin 6))]
  · simp
  · intro σ _ hσ
    rw [if_neg]
    intro h
    apply hσ
    ext j
    exact congrArg Fin.val (m0_injective (h j)).symm
  · simp

theorem perm_eq_one_of_strictMono (σ : Perm (Fin 6)) (h : StrictMono σ) : σ = 1 := by
  have h1 := Finset.orderEmbOfFin_unique (s := (univ : Finset (Fin 6))) (by simp)
    (f := σ) (fun _ => mem_univ _) h
  have h2 := Finset.orderEmbOfFin_unique (s := (univ : Finset (Fin 6))) (by simp)
    (f := id) (fun _ => mem_univ _) strictMono_id
  ext j
  have := congrFun (h1.trans h2.symm) j
  simp at this
  rw [this]
  rfl

theorem Cf_strictAnti (v : Fin 6 → ℕ) (hv : StrictAnti v) (hne : v ≠ m0) : Cf v = 0 := by
  unfold Cf
  apply Finset.sum_eq_zero
  intro σ _
  rw [if_neg]
  intro h
  have hmono : StrictMono σ := by
    intro a b hab
    have := hv hab
    rw [h a, h b] at this
    exact lt_of_not_ge (fun hle => absurd (StrictAnti.antitone m0_strictAnti hle) (not_le.mpr this))
  have := perm_eq_one_of_strictMono σ hmono
  subst this
  exact hne (funext fun j => by simpa using h j)

/-! ### A bubble-sort evaluation of `Cf`, checked by the kernel -/

/-- Sort `v` into decreasing order by adjacent swaps, flipping the sign at each swap; `none` when
the fuel runs out. -/
def altEval : ℕ → (Fin 6 → ℕ) → Option ℤ
  | 0, _ => none
  | k + 1, v =>
    if v = m0 then some 1 else
    match (List.finRange 5).find? (fun i => decide (v i.castSucc ≤ v i.succ)) with
    | none => some 0
    | some i => if v i.castSucc = v i.succ then some 0 else
        (altEval k (v ∘ Equiv.swap i.castSucc i.succ)).map (fun z => -z)

theorem altEval_spec : ∀ (k : ℕ) (v : Fin 6 → ℕ) (z : ℤ), altEval k v = some z → Cf v = z
  | 0, v, z, h => by simp [altEval] at h
  | k + 1, v, z, h => by
    simp only [altEval] at h
    split_ifs at h with hv
    · cases h
      rw [hv]
      exact Cf_m0
    · split at h
      · rename_i hnone
        cases h
        apply Cf_strictAnti v _ hv
        rw [List.find?_eq_none] at hnone
        have hm : StrictMono (fun i => OrderDual.toDual (v i)) := by
          rw [Fin.strictMono_iff_lt_succ]
          intro i
          have := hnone i (List.mem_finRange i)
          simp only [decide_eq_true_eq, not_le] at this
          exact this
        exact fun a b hab => hm hab
      · rename_i i _
        split_ifs at h with heq
        · cases h
          exact Cf_eq_zero_of_eq v _ _ (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne heq
        · obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.mp h
          have := altEval_spec k _ z' hz'
          rw [Cf_swap v _ _ (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne] at this
          omega

/-! ### Expanding x^λ ∏_{i<j} (x_i + t x_j) -/

/-- λ = (10, 8, 6, 4, 2, 0). -/
def lam0 : Fin 6 → ℕ := ![10, 8, 6, 4, 2, 0]

/-- μ₀ = (6, 6, 6, 4, 4, 4). -/
def mu0 : Fin 6 → ℕ := ![6, 6, 6, 4, 4, 4]

theorem admissible_lam0 : Admissible lam0 := by
  unfold Admissible
  decide

theorem m0_eq : m0 = mu0 + δ 6 := by
  funext i
  fin_cases i <;> rfl

/-- The pairs (i, j) with i < j. -/
def pairs : Finset (Fin 6 × Fin 6) := univ.filter (fun p => p.1 < p.2)

/-- The exponent of x_i contributed by the factors: the pairs in S supply t x_j, the others x_i. -/
def score (S : Finset (Fin 6 × Fin 6)) (i : Fin 6) : ℕ :=
  (S.filter (fun p => p.2 = i)).card + ((pairs \ S).filter (fun p => p.1 = i)).card

theorem prod_Ioi_eq_pairs {M : Type*} [CommMonoid M] (F : Fin 6 → Fin 6 → M) :
    ∏ i, ∏ j ∈ Ioi i, F i j = ∏ p ∈ pairs, F p.1 p.2 := by
  rw [pairs, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

theorem prod_fiber {M : Type*} [CommMonoid M] (S : Finset (Fin 6 × Fin 6))
    (k : Fin 6 × Fin 6 → Fin 6) (x : Fin 6 → M) :
    ∏ p ∈ S, x (k p) = ∏ i, x i ^ (S.filter (fun p => k p = i)).card := by
  rw [← Finset.prod_fiberwise S k (fun p => x (k p))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Finset.prod_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.prod_const]

theorem monomial_eq_prod (e : Fin 6 → ℕ) (a : Polynomial ℤ) :
    monomial (Finsupp.equivFunOnFinite.symm e) a = C a * ∏ i, (X i : Poly 6) ^ e i := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp

theorem g_expand :
    xpow lam0 * ∏ i, ∏ j ∈ Ioi i, ((X i : Poly 6) - C (-Polynomial.X) * X j) =
      ∑ S ∈ pairs.powerset,
        monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card) := by
  rw [prod_Ioi_eq_pairs (fun i j => (X i : Poly 6) - C (-Polynomial.X) * X j)]
  have hb : ∀ p ∈ pairs, ((X p.1 : Poly 6) - C (-Polynomial.X) * X p.2) =
      C Polynomial.X * X p.2 + X p.1 := by
    intro p _
    simp only [map_neg]
    ring
  rw [Finset.prod_congr rfl hb, Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [monomial_eq_prod, Finset.prod_mul_distrib, Finset.prod_const,
    prod_fiber S (fun p => p.2) (fun i => (X i : Poly 6)),
    prod_fiber (pairs \ S) (fun p => p.1) (fun i => (X i : Poly 6))]
  simp only [xpow, score, pow_add, Finset.prod_mul_distrib, map_pow]
  ring

/-! ### Reading off the coefficient -/

theorem alt_sum {ι' : Type*} (s : Finset ι') (f : ι' → Poly 6) :
    alt (∑ x ∈ s, f x) = ∑ x ∈ s, alt (f x) := by
  unfold alt
  simp only [map_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem mapDomain_eq_iff (σ : Perm (Fin 6)) (d : Fin 6 →₀ ℕ) :
    Finsupp.mapDomain σ d = Finsupp.equivFunOnFinite.symm m0 ↔ ∀ j, d j = m0 (σ j) := by
  constructor
  · intro h j
    have := congrArg (fun f => f (σ j)) h
    simpa [Finsupp.mapDomain_equiv_apply] using this
  · intro h
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    simpa using h (σ.symm i)

theorem coeff_alt_monomial (d : Fin 6 →₀ ℕ) (a : Polynomial ℤ) :
    (alt (monomial d a)).coeff (Finsupp.equivFunOnFinite.symm m0) = (Cf d : Polynomial ℤ) * a := by
  unfold alt Cf
  rw [coeff_sum, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [show ((Perm.sign σ : ℤ) : Poly 6) = C ((Perm.sign σ : ℤ) : Polynomial ℤ) by simp,
    coeff_C_mul, rename_monomial, coeff_monomial]
  by_cases h : ∀ j, d j = m0 (σ j)
  · rw [if_pos ((mapDomain_eq_iff σ d).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((mapDomain_eq_iff σ d).mp h')), if_neg h]
    simp

/-- `Option ℤ` read as `WithTop ℤ`: `none` becomes `⊤`, which absorbs sums. -/
def wt (o : Option ℤ) : WithTop ℤ := o

/-- The kernel evaluates the bubble sort on all 1365 sets of eleven pairs. The sum is taken in
`WithTop ℤ` (that is, `Option ℤ` with `none = ⊤` absorbing), so its value `-1` also certifies that no
evaluation ran out of fuel. -/
theorem altEval_sum :
    (∑ S ∈ pairs.powersetCard 11, wt (altEval 20 (fun i => lam0 i + score S i))) =
      ((-1 : ℤ) : WithTop ℤ) := by
  decide +kernel

theorem sum_Cf : (∑ S ∈ pairs.powersetCard 11, Cf (fun i => lam0 i + score S i)) = -1 := by
  have hsome : ∀ S ∈ pairs.powersetCard 11,
      ∃ z : ℤ, altEval 20 (fun i => lam0 i + score S i) = some z := by
    intro S hS
    cases hc : altEval 20 (fun i => lam0 i + score S i) with
    | some z => exact ⟨z, rfl⟩
    | none =>
      exfalso
      have htop : (∑ S ∈ pairs.powersetCard 11,
          wt (altEval 20 (fun i => lam0 i + score S i))) = ⊤ :=
        WithTop.sum_eq_top.mpr ⟨S, hS, by rw [hc]; rfl⟩
      rw [altEval_sum] at htop
      exact WithTop.coe_ne_top htop
  have hval : ∀ S ∈ pairs.powersetCard 11, wt (altEval 20 (fun i => lam0 i + score S i)) =
      ((Cf (fun i => lam0 i + score S i) : ℤ) : WithTop ℤ) := by
    intro S hS
    obtain ⟨z, hz⟩ := hsome S hS
    rw [hz, altEval_spec 20 _ z hz]
    rfl
  have h := altEval_sum
  rw [Finset.sum_congr rfl hval, ← WithTop.coe_sum] at h
  exact WithTop.coe_inj.mp h

/-- The coefficient of x^{(11,10,9,6,5,4)} in Alt(x^λ ∏_{i<j}(x_i + t x_j)), read off term by term. -/
theorem coeff_target_step1 :
    alt (xpow lam0 * ∏ i, ∏ j ∈ Ioi i, ((X i : Poly 6) - C (-Polynomial.X) * X j)) =
      ∑ S ∈ pairs.powerset,
        alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card)) := by
  rw [g_expand, alt_sum]

set_option maxRecDepth 100000 in
theorem coeff_target_step2 :
    (∑ S ∈ pairs.powerset,
        alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card))).coeff (Finsupp.equivFunOnFinite.symm m0) =
      ∑ S ∈ pairs.powerset,
        (alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card))).coeff (Finsupp.equivFunOnFinite.symm m0) :=
  coeff_sum _ _ _

theorem coeff_target_step2b :
    (∑ S ∈ pairs.powerset,
        alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card))).coeff (Finsupp.equivFunOnFinite.symm m0) =
      ∑ S ∈ pairs.powerset,
        (alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card))).coeff (Finsupp.equivFunOnFinite.symm m0) := by
  rw [coeff_sum]

theorem coeff_target_step2c :
    (∑ S ∈ pairs.powerset,
        alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card))).coeff (Finsupp.equivFunOnFinite.symm m0) =
      ∑ S ∈ pairs.powerset,
        (alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card))).coeff (Finsupp.equivFunOnFinite.symm m0) := by
  simp only [coeff_sum]

theorem coeff_target_step2d :
    (∑ S ∈ pairs.powerset,
        alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card))).coeff (Finsupp.equivFunOnFinite.symm m0) =
      ∑ S ∈ pairs.powerset,
        (alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card))).coeff (Finsupp.equivFunOnFinite.symm m0) :=
  map_sum (coeffAddMonoidHom (Finsupp.equivFunOnFinite.symm m0)) _ _

set_option maxRecDepth 100000 in
theorem coeff_target_step3 :
    (∑ S ∈ pairs.powerset,
        (alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card))).coeff (Finsupp.equivFunOnFinite.symm m0)).coeff 11 =
      ∑ S ∈ pairs.powerset,
        ((alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card))).coeff (Finsupp.equivFunOnFinite.symm m0)).coeff 11 :=
  Polynomial.finsetSum_coeff _ _ _

theorem coeff_target_step3b :
    (∑ S ∈ pairs.powerset,
        (alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card))).coeff (Finsupp.equivFunOnFinite.symm m0)).coeff 11 =
      ∑ S ∈ pairs.powerset,
        ((alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card))).coeff (Finsupp.equivFunOnFinite.symm m0)).coeff 11 := by
  rw [Polynomial.finsetSum_coeff]

theorem coeff_target_step3c :
    (∑ S ∈ pairs.powerset,
        (alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card))).coeff (Finsupp.equivFunOnFinite.symm m0)).coeff 11 =
      ∑ S ∈ pairs.powerset,
        ((alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card))).coeff (Finsupp.equivFunOnFinite.symm m0)).coeff 11 := by
  simp only [Polynomial.finsetSum_coeff]

theorem coeff_target_step3d :
    (∑ S ∈ pairs.powerset,
        (alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card))).coeff (Finsupp.equivFunOnFinite.symm m0)).coeff 11 =
      ∑ S ∈ pairs.powerset,
        ((alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card))).coeff (Finsupp.equivFunOnFinite.symm m0)).coeff 11 :=
  map_sum (Polynomial.lcoeff ℤ 11) _ _

theorem coeff_target_step4 :
    ∑ S ∈ pairs.powerset,
        ((alt (monomial (Finsupp.equivFunOnFinite.symm (fun i => lam0 i + score S i))
          (Polynomial.X ^ S.card))).coeff (Finsupp.equivFunOnFinite.symm m0)).coeff 11 =
      ∑ S ∈ pairs.powerset,
        (((Cf (fun i => lam0 i + score S i) : ℤ) : Polynomial ℤ) * Polynomial.X ^ S.card).coeff 11 := by
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [coeff_alt_monomial, Finsupp.coe_equivFunOnFinite_symm]

theorem coeff_target_expand :
    ((alt (xpow lam0 * ∏ i, ∏ j ∈ Ioi i, ((X i : Poly 6) - C (-Polynomial.X) * X j))).coeff (Finsupp.equivFunOnFinite.symm m0)).coeff 11 =
      ∑ S ∈ pairs.powerset,
        (((Cf (fun i => lam0 i + score S i) : ℤ) : Polynomial ℤ) * Polynomial.X ^ S.card).coeff 11 := by
  rw [coeff_target_step1, coeff_target_step2, coeff_target_step3, coeff_target_step4]

theorem coeff_target_ite :
    ∑ S ∈ pairs.powerset,
        (((Cf (fun i => lam0 i + score S i) : ℤ) : Polynomial ℤ) * Polynomial.X ^ S.card).coeff 11 =
      ∑ S ∈ pairs.powerset, if S.card = 11 then Cf (fun i => lam0 i + score S i) else 0 := by
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h1 h2 h2 <;> first | omega | simp

theorem coeff_target_filter :
    (∑ S ∈ pairs.powerset, if S.card = 11 then Cf (fun i => lam0 i + score S i) else 0) =
      ∑ S ∈ pairs.powersetCard 11, Cf (fun i => lam0 i + score S i) := by
  rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter]

/-- The t¹¹ coefficient of the coefficient of x^{(11,10,9,6,5,4)} in Alt(x^λ ∏_{i<j}(x_i + t x_j)). -/
theorem coeff_target :
    ((alt (xpow lam0 * ∏ i, ∏ j ∈ Ioi i, ((X i : Poly 6) - C (-Polynomial.X) * X j))).coeff (Finsupp.equivFunOnFinite.symm m0)).coeff 11
      = -1 := by
  rw [coeff_target_expand, coeff_target_ite, coeff_target_filter]
  exact sum_Cf

end HallLittlewoodSchur
