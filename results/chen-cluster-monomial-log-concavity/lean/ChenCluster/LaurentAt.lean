import ChenCluster.Disproof

/-!
# Laurent lists evaluated at an arbitrary cluster

`evAt y p` evaluates a Laurent list at a cluster y = (y₁, …, y₇) of nonzero elements of ℱ, as
`ev` does at the initial cluster. The multiplicativity lemmas need only y_i ≠ 0. `back_step`
reads an exchange relation backwards: if σ' = μ_k(σ) and the variables of σ' are known in
y-coordinates, a certified list gives σ_k in y-coordinates.
-/

namespace ChenCluster

open MvPolynomial

/-- The Laurent monomial y^α = ∏ y_i^{α_i}. -/
noncomputable def ymon {n : ℕ} (y : Fin n → Fn n) (α : Fin n → ℤ) : Fn n := ∏ i, y i ^ α i

noncomputable def evAt (y : Fin 7 → Fn 7) (p : LP) : Fn 7 :=
  (p.map (fun x => (x.2 : Fn 7) * ymon y (toFun x.1))).sum

section
variable (y : Fin 7 → Fn 7) (hy : ∀ i, y i ≠ 0)
include hy

theorem ymon_add (α β : Fin 7 → ℤ) : ymon y (α + β) = ymon y α * ymon y β := by
  unfold ymon
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Pi.add_apply, zpow_add₀ (hy i)]

theorem evAt_mulLP (p q : LP) : evAt y (mulLP p q) = evAt y p * evAt y q := by
  have shift : ∀ (x : Exp × ℤ) (q : LP),
      evAt y (q.map (fun z => (addE x.1 z.1, x.2 * z.2))) =
        (x.2 : Fn 7) * ymon y (toFun x.1) * evAt y q := by
    intro x q
    induction q with
    | nil => simp [evAt]
    | cons z q ih =>
      simp only [evAt, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, toFun_addE, ymon_add y hy]
      push_cast
      ring
  induction p with
  | nil => simp [mulLP, evAt]
  | cons x p ih =>
    have : mulLP (x :: p) q = q.map (fun z => (addE x.1 z.1, x.2 * z.2)) ++ mulLP p q := by
      simp [mulLP, List.flatMap_cons]
    rw [this]
    simp only [evAt, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [show ((q.map (fun z => (addE x.1 z.1, x.2 * z.2))).map
        (fun x => (x.2 : Fn 7) * ymon y (toFun x.1))).sum =
        evAt y (q.map (fun z => (addE x.1 z.1, x.2 * z.2))) from rfl, shift, ih]
    simp only [evAt]
    ring

theorem evAt_oneLP : evAt y oneLP = 1 := by
  have : toFun zeroE = 0 := by funext i; fin_cases i <;> rfl
  simp [evAt, oneLP, this, ymon]

theorem evAt_powLP (p : LP) : ∀ k, evAt y (powLP p k) = evAt y p ^ k
  | 0 => by simp [powLP, evAt_oneLP y hy]
  | k + 1 => by rw [powLP, evAt_mulLP y hy, evAt_powLP p k, pow_succ']

theorem evAt_monLP (Ls : Fin 7 → LP) (e : Fin 7 → ℕ) :
    evAt y (monLP Ls e) = ∏ j, evAt y (Ls j) ^ e j := by
  simp only [monLP, evAt_mulLP y hy, evAt_powLP y hy, Fin.prod_univ_seven, mul_assoc]

end

theorem evAt_append (y : Fin 7 → Fn 7) (p q : LP) : evAt y (p ++ q) = evAt y p + evAt y q := by
  simp [evAt, List.map_append, List.sum_append]

theorem evAt_eq_sum (y : Fin 7 → Fn 7) (p : LP) (S : Finset Exp) (hS : ∀ x ∈ p, x.1 ∈ S) :
    evAt y p = ∑ a ∈ S, (coeffOf p a : Fn 7) * ymon y (toFun a) := by
  induction p with
  | nil => simp [evAt, coeffOf_nil]
  | cons x p ih =>
    have h := ih (fun z hz => hS z (List.mem_cons_of_mem _ hz))
    simp only [evAt, List.map_cons, List.sum_cons] at h ⊢
    rw [h]
    simp only [coeffOf_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single x.1]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h'
      exact absurd (hS x List.mem_cons_self) h'

theorem evAt_eq_of_eqLP (y : Fin 7 → Fn 7) {p q : LP} (h : eqLP p q = true) : evAt y p = evAt y q := by
  classical
  let S : Finset Exp := (keys p ++ keys q).toFinset
  rw [evAt_eq_sum y p S (fun x hx => by simp [S, mem_keys hx]),
    evAt_eq_sum y q S (fun x hx => by simp [S, mem_keys hx])]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  simp only [eqLP, List.all_eq_true, decide_eq_true_eq] at h
  rw [h a (by simpa [S] using ha)]

theorem toFinsupp_sumAt (y : Fin 7 → Fn 7) (p : LP) :
    (toFinsupp p).sum (fun α a => (a : Fn 7) * ymon y α) = evAt y p := by
  induction p with
  | nil => simp [toFinsupp, evAt]
  | cons x p ih =>
    simp only [toFinsupp, evAt, List.map_cons, List.sum_cons] at ih ⊢
    rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring), ih,
      Finsupp.sum_single_index (by simp)]

theorem evAt_unit (y : Fin 7 → Fn 7) (i : Fin 7) : evAt y (Ls0 i) = y i := by
  have ht : toFun (unitE i) = fun j => if j = i then 1 else 0 :=
    toFun_ofFn (fun j : Fin 7 => if j = i then (1 : ℤ) else 0)
  simp only [evAt, Ls0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Int.cast_one, one_mul, ht, ymon]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- (μ_k σ)'s mutated column is the negative of σ's. -/
theorem matMut_col (B : Matrix (Fin 7) (Fin 7) ℤ) (k j : Fin 7) : matMut B k j k = -B j k := by
  simp [matMut]

theorem prod_update_of_zero (x : Fin 7 → Fn 7) (k : Fin 7) (v : Fn 7) (e : Fin 7 → ℕ) (hk : e k = 0) :
    ∏ j, Function.update x k v j ^ e j = ∏ j, x j ^ e j := by
  refine Finset.prod_congr rfl (fun j _ => ?_)
  by_cases h : j = k
  · subst h
    simp [hk]
  · rw [Function.update_of_ne h]

/-- Reading an exchange relation backwards. -/
theorem back_step (σ : (Fin 7 → Fn 7) × Matrix (Fin 7) (Fin 7) ℤ) (k : Fin 7)
    (y : Fin 7 → Fn 7) (hy : ∀ i, y i ≠ 0) (Ls : Fin 7 → LP) (L' : LP)
    (hkk : σ.2 k k = 0) (hne : (seedMut σ k).1 k ≠ 0)
    (hLs : ∀ j, evAt y (Ls j) = (seedMut σ k).1 j)
    (hchk : eqLP (mulLP L' (Ls k))
      (monLP Ls (fun j => ((seedMut σ k).2 j k).toNat) ++
        monLP Ls (fun j => (-(seedMut σ k).2 j k).toNat)) = true) :
    evAt y L' = σ.1 k := by
  have h := evAt_eq_of_eqLP y hchk
  rw [evAt_mulLP y hy, evAt_append, evAt_monLP y hy, evAt_monLP y hy] at h
  simp only [hLs] at h
  simp only [seedMut, matMut_col, neg_neg] at h hne
  set x := σ.1 with hx
  set B := σ.2 with hB
  have hp : (B k k).toNat = 0 := by rw [hkk]; rfl
  have hn : (-B k k).toNat = 0 := by rw [hkk]; rfl
  have e1 : ∏ j, varMut x B k j ^ (-B j k).toNat = ∏ j, x j ^ (-B j k).toNat :=
    prod_update_of_zero x k _ _ hn
  have e2 : ∏ j, varMut x B k j ^ (B j k).toNat = ∏ j, x j ^ (B j k).toNat :=
    prod_update_of_zero x k _ _ hp
  rw [e1, e2] at h
  have hk : varMut x B k k = (∏ j, x j ^ (B j k).toNat + ∏ j, x j ^ (-B j k).toNat) / x k := by
    simp [varMut]
  rw [hk] at h hne
  set m := ∏ j, x j ^ (B j k).toNat + ∏ j, x j ^ (-B j k).toNat
  have hxk : x k ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hne
    exact hne rfl
  have hm : m ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hne
    exact hne rfl
  rw [add_comm] at h
  have h' : evAt y L' = m / (m / x k) := (eq_div_iff (div_ne_zero hm hxk)).mpr h
  rw [h', div_div_cancel₀ hm]

end ChenCluster
