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


private noncomputable def rpMonML (n : ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W] :
    MultilinearMap ℂ (fun _ : Fin n => W) (SymPow n W) := by
  classical
  let m := (MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ W)).compLinearMap
    (fun _ => SymmetricAlgebra.ι ℂ W)
  exact m.codRestrict (symPowSubmodule n W) (fun w => (symMonomial n W w).property)

private theorem rpMonTop (n : ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W]
    (p : Submodule ℂ (SymPow n W)) (h : ∀ w, symMonomial n W w ∈ p) : p = ⊤ := by
  apply top_unique
  rintro ⟨z, hz⟩ -
  exact Submodule.span_induction
    (p := fun x hx => (⟨x, hx⟩ : SymPow n W) ∈ p)
    (fun _ ⟨w, hw⟩ => by subst hw; exact h w)
    p.zero_mem (fun _ _ _ _ => p.add_mem) (fun c _ _ => p.smul_mem c) hz

private theorem rpExtend {n : ℕ} {W : Type u} [AddCommGroup W] [Module ℂ W]
    {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (m : MultilinearMap ℂ (fun _ : Fin n => W) Z) (p : Submodule ℂ Z)
    (S : Set W) (hS : Submodule.span ℂ S = ⊤)
    (h : ∀ w : Fin n → W, (∀ i, w i ∈ S) → m w ∈ p) (w : Fin n → W) : m w ∈ p := by
  classical
  have aux (s : Finset (Fin n)) :
      ∀ v : Fin n → W, (∀ j, j ∉ s → v j ∈ S) → m v ∈ p := by
    induction s using Finset.induction_on with
    | empty => exact fun v hv => h v (fun j => hv j (by simp))
    | @insert i s hi ih =>
      intro v hv
      let q := p.comap (m.toLinearMap v i)
      have hq : Submodule.span ℂ S ≤ q := Submodule.span_le.mpr (by
        intro x hx
        change m (Function.update v i x) ∈ p
        apply ih
        intro j hj
        by_cases hji : j = i
        · subst j; simpa using hx
        · simpa [Function.update_of_ne hji] using hv j (by simp [hji, hj]))
      have ht : v i ∈ Submodule.span ℂ S := by rw [hS]; trivial
      have hh := hq ht
      change m (Function.update v i (v i)) ∈ p at hh
      simpa using hh
  exact aux Finset.univ w (by simp)

private theorem rpSplit {A W : Type*} [CommRing A] [Algebra ℂ A]
    [AddCommGroup W] [Module ℂ W] (l : W →ₗ[ℂ] A) (f : A →ₗ[ℂ] ℂ)
    (c : A) (n : ℕ) (h : ∀ x, f (l x ^ (n+1) * c) = 0) (x y : W) :
    f (l x ^ n * (l y * c)) = 0 := by
  classical
  let d (j : ℕ) : ℂ := ((n+1).choose j : ℂ) * f (l y ^ j * l x ^ (n+1-j) * c)
  let p : Polynomial ℂ := ∑ j ∈ Finset.range (n+2), Polynomial.C (d j) * Polynomial.X ^ j
  have hn (k : ℕ) (z : A) : f ((k : A) * z) = (k : ℂ) * f z := by
    simp only [← nsmul_eq_mul, map_nsmul]
  have term (t : ℂ) (j : ℕ) :
      f (((t • l y) ^ j * l x ^ (n+1-j) * ((n+1).choose j : A)) * c) = d j * t^j := by
    rw [smul_pow, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, map_smul]
    rw [show l y ^ j * l x ^ (n+1-j) * ((n+1).choose j : A) * c =
        ((n+1).choose j : A) * (l y ^ j * l x ^ (n+1-j) * c) by ac_rfl, hn]
    simp [d, smul_eq_mul, mul_comm]
  have hp : p = 0 := Polynomial.funext (by
    intro t
    have ht := h (t • y + x)
    rw [map_add, map_smul, add_pow, Finset.sum_mul, map_sum] at ht
    simp only [term] at ht
    simpa [p, Polynomial.eval_finsetSum] using ht)
  have hc := congrArg (fun q : Polynomial ℂ => q.coeff 1) hp
  have h1 : 1 ∈ Finset.range (n+2) := Finset.mem_range.mpr (by omega)
  have hd : d 1 = 0 := by
    simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, h1] using hc
  have hd' : ((n+1 : ℕ) : ℂ) * f (l x ^ n * (l y * c)) = 0 := by
    simpa [d, mul_comm, mul_left_comm, mul_assoc] using hd
  exact (mul_eq_zero.mp hd').resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

private theorem rpPolar {A W : Type*} [CommRing A] [Algebra ℂ A]
    [AddCommGroup W] [Module ℂ W] (l : W →ₗ[ℂ] A) (f : A →ₗ[ℂ] ℂ)
    (n : ℕ) (c : A) (h : ∀ x, f (l x ^ n * c) = 0) (w : Fin n → W) :
    f ((∏ i, l (w i)) * c) = 0 := by
  induction n generalizing c with
  | zero => simpa using h 0
  | succ n ih =>
    have hs := ih (l (w 0) * c) (fun x => rpSplit l f c n h x (w 0)) (fun i => w i.succ)
    rw [Fin.prod_univ_succ]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hs

private theorem rpPureTop (b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule.span ℂ (Set.range (fun x : V => symMonomial b V (fun _ => x))) = ⊤ := by
  classical
  let p := Submodule.span ℂ (Set.range (fun x : V => symMonomial b V (fun _ => x)))
  change p = ⊤
  apply rpMonTop
  intro w
  let q := p.map (symPowSubmodule b V).subtype
  have hraw : symMonomialRaw b V w ∈ q := by
    by_contra hn
    obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem hn
    apply hf
    let l := SymmetricAlgebra.ι ℂ V
    have hp (x : V) : f (l x ^ b * 1) = 0 := by
      have hqx : symMonomialRaw b V (fun _ => x) ∈ q :=
        ⟨symMonomial b V (fun _ => x), Submodule.subset_span ⟨x, rfl⟩, rfl⟩
      have hx := hk hqx
      change f (symMonomialRaw b V (fun _ => x)) = 0 at hx
      simpa [symMonomialRaw, l] using hx
    simpa [symMonomialRaw, l] using rpPolar l f b 1 hp w
  obtain ⟨z, hz, he⟩ := hraw
  have he' : z = symMonomial b V w := Subtype.ext he
  exact he' ▸ hz

theorem row_powers_span (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule.span ℂ (Set.range (fun y : Fin a → V =>
      symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => y i)))) = ⊤ := by
  classical
  apply rpMonTop
  intro w
  apply rpExtend (rpMonML a (SymPow b V)) _ _ (rpPureTop b V) _ w
  intro v hv
  choose y hy using hv
  exact Submodule.subset_span ⟨y, congrArg (symMonomial a (SymPow b V)) (funext hy)⟩



end Problem
