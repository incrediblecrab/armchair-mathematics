import Mathlib

universe u

namespace Problem

noncomputable def symMonomialRaw (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) : SymmetricAlgebra ℂ V :=
  ∏ i : Fin n, SymmetricAlgebra.ι ℂ V (v i)

noncomputable def symPowSubmodule (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (SymmetricAlgebra ℂ V) :=
  Submodule.span ℂ (Set.range (symMonomialRaw n V))

abbrev SymPow (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :=
  ↥(symPowSubmodule n V)

noncomputable def symMonomial (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) : SymPow n V :=
  ⟨symMonomialRaw n V v, Submodule.subset_span (Set.mem_range_self v)⟩

noncomputable def canonicalFormula (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin b → Fin a → V) : SymPow a (SymPow b V) := by
  classical
  exact
    ((a.factorial : ℂ) ^ b)⁻¹ •
      ∑ σ : Fin b → Equiv.Perm (Fin a),
        symMonomial a (SymPow b V)
          (fun i => symMonomial b V (fun j => v j ((σ j) i)))

def IsCanonicalMap (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)) : Prop :=
  ∀ v : Fin b → Fin a → V,
    μ (symMonomial b (SymPow a V) (fun j => symMonomial a V (v j))) =
      canonicalFormula a b V v

def P : Prop :=
  ∃ k : ℕ, ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a b : ℕ),
    2 ≤ a → a ^ k + k ≤ b →
      ∃ μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
        IsCanonicalMap a b V μ ∧ Function.Surjective μ ∧
          ∀ ν : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
            IsCanonicalMap a b V ν → ν = μ


open scoped Pointwise
noncomputable section

private theorem column_power_span {A I : Type*} [CommSemiring A] [Algebra ℂ A]
    (c : I → A) (d : ℕ) :
    (Submodule.span ℂ (Set.range c)) ^ d =
      Submodule.span ℂ (Set.range (fun C : Fin d → I => ∏ h, c (C h))) := by
  classical
  rw [Submodule.span_pow]
  congr 1
  ext x
  rw [Set.mem_pow]
  constructor
  · rintro ⟨f, rfl⟩
    choose g hg using fun i => (f i).property
    refine ⟨g, ?_⟩
    simp_rw [hg]
    simp [List.prod_ofFn]
  · rintro ⟨g, rfl⟩
    exact ⟨fun i => ⟨c (g i), Set.mem_range_self (g i)⟩, by simp [List.prod_ofFn]⟩

private abbrev ORing (a d : ℕ) := MvPolynomial (Fin a × Fin d) ℂ
private def oX {a d : ℕ} (i : Fin a) (j : Fin d) : ORing a d :=
  MvPolynomial.X (i,j)
private def oAtom {a d : ℕ} (i : Fin a) : Option (Fin d) → ORing a d
  | none => 1
  | some j => oX i j
private def oTerm {a d : ℕ} (c : Fin a → Option (Fin d)) (σ : Equiv.Perm (Fin a)) :
    ORing a d := ∏ i, oAtom (σ i) (c i)
private def oCol {a d : ℕ} (c : Fin a → Option (Fin d)) : ORing a d :=
  ∑ σ, oTerm c σ
private def oM (a d : ℕ) : Submodule ℂ (ORing a d) :=
  Submodule.span ℂ (Set.range oCol)
private theorem col_in {a d} (c : Fin a → Option (Fin d)) : oCol c ∈ oM a d :=
  Submodule.subset_span (Set.mem_range_self c)
private theorem col_none (a d : ℕ) :
    oCol (fun _ : Fin a => (none : Option (Fin d))) = (a.factorial : ℂ) • (1 : ORing a d) := by
  simp [oCol, oTerm, oAtom, Fintype.card_perm, Nat.cast_smul_eq_nsmul]
private theorem unit_in (a d : ℕ) : (1 : ORing a d) ∈ oM a d := by
  have h := col_in (d := d) (fun _ : Fin a => none)
  rw [col_none] at h
  simpa [smul_smul, Nat.factorial_ne_zero] using (oM a d).smul_mem (a.factorial : ℂ)⁻¹ h

private def oD {a d} (j : Fin d) : Derivation ℂ (ORing a d) (ORing a d) :=
  MvPolynomial.mkDerivation ℂ (fun p : Fin a × Fin d => oX p.1 p.2 * oX p.1 j)
private def oP (a : ℕ) {d} (j : Fin d) : ORing a d := ∑ i, oX i j

private theorem oDprod {A ι : Type*} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (s : Finset ι) (f g : ι → A)
    (hg : ∀ i, D (f i) = f i * g i) :
    D (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.map_one_eq_zero]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, D.leibniz, ih, hg]
    simp only [smul_eq_mul]
    ring

private theorem term_fill {a d} (c : Fin a → Option (Fin d)) (σ : Equiv.Perm (Fin a))
    (i : Fin a) (j : Fin d) (hi : c i = none) :
    oTerm (Function.update c i (some j)) σ = oTerm c σ * oX (σ i) j := by
  classical
  have he : (fun k => oAtom (σ k) (Function.update c i (some j) k)) =
      Function.update (fun k => oAtom (σ k) (c k)) i (oX (σ i) j) := by
    funext k
    by_cases h : k = i
    · subst k; simp [oAtom]
    · simp [Function.update_of_ne h]
  unfold oTerm
  rw [he, Finset.prod_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
    Finset.prod_erase _ (by simp [hi, oAtom])]
  exact mul_comm _ _

private def oFill {a d} (c : Fin a → Option (Fin d)) (i : Fin a) (j : Fin d) : ORing a d :=
  if c i = none then oCol (Function.update c i (some j)) else 0

private theorem col_recur {a d} (c : Fin a → Option (Fin d)) (j : Fin d) :
    oCol c * oP a j = oD (a := a) j (oCol c) + ∑ i, oFill c i j := by
  classical
  let D := oD (a := a) j
  have step (σ : Equiv.Perm (Fin a)) :
      oTerm c σ * oP a j = D (oTerm c σ) +
        ∑ i, if c i = none then oTerm (Function.update c i (some j)) σ else 0 := by
    let g (i : Fin a) : ORing a d := if c i = none then 0 else oX (σ i) j
    have hg (i : Fin a) : D (oAtom (σ i) (c i)) = oAtom (σ i) (c i) * g i := by
      cases h : c i with
      | none => simp [h, g, oAtom, D.map_one_eq_zero]
      | some k => simp [h, g, oAtom, D, oD, oX, MvPolynomial.mkDerivation_X]
    have hd := oDprod D Finset.univ _ _ hg
    change D (oTerm c σ) = oTerm c σ * ∑ i, g i at hd
    rw [hd, oP, ← Equiv.sum_comp σ (fun i => oX i j), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : c i = none <;> simp [g, hi, term_fill]
  unfold oCol
  rw [Finset.sum_mul, map_sum]
  simp_rw [step]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : c i = none <;> simp [oFill, hi, oCol]

private theorem fills_in {a d} (c : Fin a → Option (Fin d)) (j : Fin d) :
    (∑ i, oFill c i j) ∈ oM a d := by
  apply Submodule.sum_mem
  intro i _
  by_cases hi : c i = none
  · simpa [oFill, hi] using col_in (Function.update c i (some j))
  · simp [oFill, hi]

private theorem oD_smul {a d} (j : Fin d) (z : ℂ) (v : ORing a d) :
    oD j (z • v) = z • oD j v := (oD j).toLinearMap.map_smul z v

private theorem p_in {a d} (j : Fin d) : oP a j ∈ oM a d := by
  let c : Fin a → Option (Fin d) := fun _ => none
  have h := col_recur c j
  have he : oCol c = (a.factorial : ℂ) • (1 : ORing a d) := col_none a d
  rw [he, smul_mul_assoc, one_mul, oD_smul, Derivation.map_one_eq_zero, smul_zero, zero_add] at h
  have hm := fills_in c j
  rw [← h] at hm
  simpa [smul_smul, Nat.factorial_ne_zero] using (oM a d).smul_mem (a.factorial : ℂ)⁻¹ hm

private theorem D_col_in {a d} (c : Fin a → Option (Fin d)) (j : Fin d) :
    oD j (oCol c) ∈ oM a d * oM a d := by
  rw [eq_sub_of_add_eq (col_recur c j).symm]
  apply Submodule.sub_mem
  · exact Submodule.mul_mem_mul (col_in c) (p_in j)
  · simpa using Submodule.mul_mem_mul (fills_in c j) (unit_in a d)

private theorem D_pow_in {a d} (j : Fin d) (n : ℕ) {x : ORing a d}
    (hx : x ∈ oM a d ^ n) : oD j x ∈ oM a d ^ (n+1) := by
  let M := oM a d
  change x ∈ M ^ n at hx
  change oD j x ∈ M ^ (n+1)
  have hc : M ≤ (M*M).comap (oD j).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    exact D_col_in c j
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    obtain ⟨z,rfl⟩ := Submodule.mem_one.mp hx
    rw [Algebra.algebraMap_eq_smul_one, oD_smul, Derivation.map_one_eq_zero, smul_zero]
    exact Submodule.zero_mem _
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun v => oD j v ∈ M ^ (n+1+1)) hx ?_ ?_
    · intro y hy z hz
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      apply Submodule.add_mem
      · have hdz : oD j z ∈ M * M := hc hz
        simpa only [pow_succ, mul_assoc] using Submodule.mul_mem_mul hy hdz
      · rw [mul_comm, pow_succ]
        exact Submodule.mul_mem_mul (ih hy) hz
    · intro y z hy hz
      rw [map_add]
      exact Submodule.add_mem _ hy hz

private def oRow {a d} (i : Fin a) : List (Fin d) → ORing a d
  | [] => 1
  | j :: l => oX i j * oRow i l

private theorem row_append {a d} (i : Fin a) (l t : List (Fin d)) :
    oRow i (l++t) = oRow i l * oRow i t := by
  induction l with
  | nil => simp [oRow]
  | cons j l ih => simp [oRow, ih, mul_assoc]

private theorem D_row {a d} (j : Fin d) (i : Fin a) (l : List (Fin d)) :
    oD j (oRow i l) = (l.length : ORing a d) * (oX i j * oRow i l) := by
  induction l with
  | nil => simp [oRow, Derivation.map_one_eq_zero]
  | cons k l ih =>
    have h : oD j (oX i k) = oX i k * oX i j := MvPolynomial.mkDerivation_X ℂ _ _
    simp only [oRow, Derivation.leibniz, smul_eq_mul, ih, h, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    ring

private theorem trace_in {a d} (l : List (Fin d)) :
    (∑ i : Fin a, oRow i l) ∈ oM a d ^ l.length := by
  induction l with
  | nil =>
    simp only [List.length_nil, pow_zero, oRow]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.one_le.mp le_rfl
  | cons j l ih =>
    by_cases h : l = []
    · subst l
      simpa [oRow, oP] using (p_in (a := a) j)
    · have hlen : (l.length : ℂ) ≠ 0 := by exact_mod_cast (List.length_pos_iff.mpr h).ne'
      have hd := D_pow_in j _ ih
      have he : oD j (∑ i : Fin a, oRow i l) = (l.length : ℂ) • ∑ i : Fin a, oRow i (j::l) := by
        rw [map_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp [D_row, oRow, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      rw [he] at hd
      simpa [smul_smul, hlen] using (oM a d ^ (l.length+1)).smul_mem (l.length : ℂ)⁻¹ hd

private def oPart {a d} (σ : Equiv.Perm (Fin a)) (t : Finset (Fin a))
    (L : Fin a → List (Fin d)) : ORing a d := ∏ i ∈ t, oRow (σ i) (L i)

private theorem parts_in {a d} (t : Finset (Fin a)) (L : Fin a → List (Fin d)) :
    (∑ σ : Equiv.Perm (Fin a), oPart σ t L) ∈ oM a d ^ (∑ i ∈ t, (L i).length) := by
  classical
  induction t using Finset.induction_on generalizing L with
  | empty =>
    simp only [Finset.sum_empty, pow_zero, oPart, Finset.prod_empty]
    apply Submodule.sum_mem
    intro _ _
    exact Submodule.one_le.mp le_rfl
  | @insert x t hx ih =>
    let extra (k : Fin a) := ∑ σ : Equiv.Perm (Fin a), oPart σ t L * oRow (σ k) (L x)
    let N := (∑ i ∈ t, (L i).length) + (L x).length
    let M := oM a d ^ N
    have total : (∑ k, extra k) ∈ M := by
      have he : (∑ k, extra k) =
          (∑ σ : Equiv.Perm (Fin a), oPart σ t L) * ∑ k, oRow k (L x) := by
        unfold extra
        rw [Finset.sum_comm, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro σ _
        rw [← Finset.mul_sum, Equiv.sum_comp σ (fun k => oRow k (L x))]
      rw [he]
      simpa [M, N, pow_add] using Submodule.mul_mem_mul (ih L) (trace_in (a := a) (L x))
    have used (k : Fin a) (hk : k ∈ t) : extra k ∈ M := by
      let F (i : Fin a) := L i ++ (if i = k then L x else [])
      have hf (i : Fin a) : (F i).length =
          (L i).length + (if i = k then (L x).length else 0) := by
        by_cases h : i = k <;> simp [F, h]
      have hN : (∑ i ∈ t, (F i).length) = N := by
        simp [hf, Finset.sum_add_distrib, hk, N]
      have he (σ : Equiv.Perm (Fin a)) : oPart σ t F = oPart σ t L * oRow (σ k) (L x) := by
        have hrow (i : Fin a) : oRow (σ i) (F i) =
            oRow (σ i) (L i) * (if i = k then oRow (σ i) (L x) else 1) := by
          by_cases h : i = k <;> simp [F, h, row_append]
        simp only [oPart, hrow, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single_of_mem k hk]
        · simp
        · intro b _ hb
          simp [hb]
      have hm := ih F
      simp_rw [he] at hm
      rw [hN] at hm
      exact hm
    have fresh (k : Fin a) (hk : k ∉ t) : extra k = extra x := by
      apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap x k))
      intro σ
      have hp : oPart (σ * Equiv.swap x k) t L = oPart σ t L := by
        apply Finset.prod_congr rfl
        intro i hi
        have h₁ : i ≠ x := fun e => hx (e ▸ hi)
        have h₂ : i ≠ k := fun e => hk (e ▸ hi)
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      change _ = oPart (σ * Equiv.swap x k) t L * oRow ((σ * Equiv.swap x k) x) (L x)
      rw [hp, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have hu := M.sum_mem used
    have hcompl : (∑ k ∈ Finset.univ \ t, extra k) ∈ M := by
      have eq := Finset.sum_sdiff (f := extra) (Finset.subset_univ t)
      rw [← eq] at total
      exact (M.add_mem_iff_left hu).mp total
    have ecompl : (∑ k ∈ Finset.univ \ t, extra k) =
        (((Finset.univ \ t).card : ℕ) : ℂ) • extra x := by
      rw [Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro k hk
      exact fresh k (Finset.mem_sdiff.mp hk).2
    have hn : ((((Finset.univ \ t).card : ℕ) : ℂ)) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hx⟩⟩).ne'
    rw [ecompl] at hcompl
    have hfinal : extra x ∈ M := by
      simpa [smul_smul, hn] using M.smul_mem ((((Finset.univ \ t).card : ℕ) : ℂ))⁻¹ hcompl
    simpa [extra, oPart, M, N, Finset.prod_insert hx, Finset.sum_insert hx, mul_comm, Nat.add_comm]
      using hfinal

private theorem row_for_set {a d : ℕ} (s : Finset (Fin d)) :
    ∃ l : List (Fin d), l.length = s.card ∧ ∀ z : Fin a, oRow z l = ∏ j ∈ s, oX z j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, fun z => by simp [oRow]⟩
  | @insert j s hj ih =>
    obtain ⟨l, hl, hr⟩ := ih
    exact ⟨j :: l, by simp [hl, hj], fun z => by simp [hj, hr, oRow]⟩

theorem orbit_sum_mem_column_span (a d : ℕ) (r : Fin d → Fin a) :
    let R := MvPolynomial (Fin a × Fin d) ℂ
    let col : (Fin a → Option (Fin d)) → R := fun c =>
      ∑ σ : Equiv.Perm (Fin a), ∏ i : Fin a,
        match c i with
        | none => (1 : R)
        | some j => MvPolynomial.X (σ i, j)
    (∑ σ : Equiv.Perm (Fin a), ∏ j : Fin d, (MvPolynomial.X (σ (r j), j) : R)) ∈
      Submodule.span ℂ (Set.range (fun C : Fin d → Fin a → Option (Fin d) =>
        ∏ h : Fin d, col (C h))) := by
  classical
  let s (i : Fin a) := Finset.univ.filter (fun j : Fin d => r j = i)
  choose L hlen hrow using fun i : Fin a => row_for_set (a := a) (s i)
  have hcard : (∑ i, (L i).length) = d := by
    simp_rw [hlen]
    simpa [s] using Finset.sum_fiberwise (Finset.univ : Finset (Fin d)) r (fun _ => (1 : ℕ))
  have he (σ : Equiv.Perm (Fin a)) : oPart σ Finset.univ L = ∏ j, oX (σ (r j)) j := by
    unfold oPart
    simp_rw [hrow]
    calc
      _ = ∏ i, ∏ j ∈ s i, oX (σ (r j)) j := by
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
      _ = _ := Finset.prod_fiberwise Finset.univ r (fun j => oX (σ (r j)) j)
  have hm := parts_in (Finset.univ : Finset (Fin a)) L
  simp_rw [he] at hm
  rw [hcard, oM, column_power_span] at hm
  exact hm

end



end Problem
