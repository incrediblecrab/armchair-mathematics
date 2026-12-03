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


namespace DiagLarge
noncomputable section

def S {W R : Type*} [CommSemiring R] [Algebra ℂ R] (N : W → R) (n : ℕ) :
    Submodule ℂ R :=
  Submodule.span ℂ (Set.range (fun f : Fin n → W => ∏ j, N (f j)))

private theorem prepend {W R : Type*} [CommSemiring R] [Algebra ℂ R] (N : W → R)
    (w : W) {n : ℕ} {x : R} (hx : x ∈ S N n) : N w * x ∈ S N (n+1) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, rfl⟩ := hy
    exact Submodule.subset_span ⟨Fin.cons w f, by simp [Fin.prod_univ_succ]⟩
  | zero => simp
  | add y z _ _ hy hz => simpa only [mul_add] using (S N (n+1)).add_mem hy hz
  | smul c y _ hy => simpa only [mul_smul_comm] using (S N (n+1)).smul_mem c hy

private theorem prepend_list {ι W R : Type*} [CommSemiring R] [Algebra ℂ R]
    (N : W → R) (w : ι → W) (l : List ι) {n : ℕ} {x : R} (hx : x ∈ S N n) :
    (l.map (N ∘ w)).prod * x ∈ S N (l.length+n) := by
  induction l with
  | nil => simpa using hx
  | cons s l ih => simpa [Nat.succ_add, mul_assoc] using prepend N (w s) ih

private theorem sum_count {ι : Type*} [Fintype ι] [DecidableEq ι] (l : List ι) :
    ∑ i : ι, l.count i = l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    calc
      ∑ i : ι, (x :: l).count i = ∑ i : ι, (l.count i + if i = x then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = x
        · subst i; simp
        · simp [h, Ne.symm h]
      _ = (x :: l).length := by simp [Finset.sum_add_distrib, ih]

private theorem extract {ι R : Type*} [DecidableEq ι] [CommMonoid R]
    (F : ι → R) (s : ι) (l : List ι) (p : ℕ) (hp : p ≤ l.count s) :
    ∃ t : List ι, t.length + p = l.length ∧
      (l.map F).prod = (t.map F).prod * F s ^ p := by
  induction l generalizing p with
  | nil =>
    have : p = 0 := by simpa using hp
    subst p
    exact ⟨[], by simp, by simp⟩
  | cons x l ih =>
    cases p with
    | zero => exact ⟨x :: l, by simp, by simp⟩
    | succ p =>
      by_cases h : x = s
      · subst x
        have hq : p ≤ l.count s := by simp at hp; omega
        obtain ⟨t, ht, he⟩ := ih p hq
        refine ⟨t, by simp only [List.length_cons]; omega, ?_⟩
        simp only [List.map_cons, List.prod_cons, he, pow_succ]
        ac_rfl
      · have hq : p+1 ≤ l.count s := by simpa [List.count_cons, h, Ne.symm h] using hp
        obtain ⟨t, ht, he⟩ := ih (p+1) hq
        refine ⟨x :: t, by simp only [List.length_cons]; omega, ?_⟩
        simp only [List.map_cons, List.prod_cons, he, mul_assoc]

theorem assemble {W R : Type*} [CommSemiring R] [Algebra ℂ R]
    {U : ℕ → Type*} (N : W → R) (T : (m : ℕ) → U m → R)
    (D p b : ℕ) (w : Fin D → W) (hD : 0 < D) (hb : D + D*p ≤ b)
    (peel : ∀ m, D ≤ m → ∀ v : U (m+1),
      T (m+1) v ∈ Submodule.span ℂ (Set.range (fun q : Fin D × U m =>
        N (w q.1) * T m q.2)))
    (pad : ∀ s v, N (w s) ^ p * T D v ∈ S N (D+p)) :
    ∀ v, T b v ∈ S N b := by
  classical
  let F : Fin D → R := N ∘ w
  have aux (n : ℕ) : ∀ l : List (Fin D), l.length + (D+n) = b →
      ∀ v : U (D+n), (l.map F).prod * T (D+n) v ∈ S N b := by
    induction n with
    | zero =>
      intro l hl v
      obtain ⟨s, hs⟩ : ∃ s : Fin D, p ≤ l.count s := by
        by_contra! h
        have H : ∑ s : Fin D, (l.count s + 1) ≤ ∑ _s : Fin D, p :=
          Finset.sum_le_sum fun s _ => h s
        simp [Finset.sum_add_distrib, sum_count] at H
        omega
      obtain ⟨t, ht, he⟩ := extract F s l p hs
      have hd : t.length + (D+p) = b := by omega
      have H := prepend_list N w t (pad s v)
      rw [hd] at H
      rw [he, mul_assoc]
      exact H
    | succ n ih =>
      intro l hl v
      have step (y : R) (hy : y ∈ Submodule.span ℂ
          (Set.range (fun q : Fin D × U (D+n) => N (w q.1) * T (D+n) q.2))) :
          (l.map F).prod * y ∈ S N b := by
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨⟨s,v'⟩, rfl⟩ := hy
          have hl' : (s :: l).length + (D+n) = b := by simp only [List.length_cons]; omega
          simpa [F, mul_assoc, mul_comm, mul_left_comm] using ih (s :: l) hl' v'
        | zero => simp
        | add y z _ _ hy hz => simpa only [mul_add] using (S N b).add_mem hy hz
        | smul c y _ hy => simpa only [mul_smul_comm] using (S N b).smul_mem c hy
      exact step _ (peel (D+n) (by omega) v)
  have he : D + (b-D) = b := by omega
  have H : ∀ v : U (D+(b-D)), T (D+(b-D)) v ∈ S N b := by
    simpa only [List.map_nil, List.prod_nil, one_mul] using aux (b-D) [] (by simp [he])
  exact (congrArg (fun m => ∀ v : U m, T m v ∈ S N b) he).mp H

abbrev W (a : ℕ) := Fin a → ℂ
abbrev R (a : ℕ) := MvPolynomial (Fin a × Fin a) ℂ
abbrev U (a m : ℕ) := Fin a → Fin m → W a
def L {a : ℕ} (i : Fin a) (w : W a) : R a :=
  ∑ t : Fin a, MvPolynomial.C (w t) * MvPolynomial.X (i, t)
def N {a : ℕ} (w : W a) : R a := ∏ i : Fin a, L i w
def T {a : ℕ} (m : ℕ) (v : U a m) : R a :=
  ∑ σ : Equiv.Perm (Fin a), ∏ i : Fin a, ∏ j : Fin m, L i (v (σ i) j)

theorem diagonal_from_frame_and_pad (a b : ℕ) (ha : 2 ≤ a) (hb : a ^ 5 ≤ b)
    (peeling : ∃ w : Fin (a^2) → W a, ∀ m, a^2 ≤ m → ∀ v : U a (m+1),
      T (m+1) v ∈ Submodule.span ℂ (Set.range (fun q : Fin (a^2) × U a m =>
        N (w q.1) * T m q.2)))
    (padding : ∀ (z : W a) (v : U a (a^2)),
      N z ^ ((a-1)*a^2) * T (a^2) v ∈ S N (a*a^2)) :
    (∑ σ : Equiv.Perm (Fin a), ∏ i : Fin a,
      (MvPolynomial.X (i, σ i) : R a) ^ b) ∈ S N b := by
  classical
  let D := a^2
  have ha0 : 0 < a := by omega
  have hD : 0 < D := by dsimp [D]; positivity
  have h1 : a-1+1 = a := by omega
  have hDD : D ≤ D*D := by simpa using Nat.mul_le_mul_left D (show 1 ≤ D by omega)
  have hbound : D + D*((a-1)*D) ≤ b := by
    calc
      _ ≤ D*D + D*((a-1)*D) := Nat.add_le_add_right hDD _
      _ = (a-1+1)*D^2 := by ring
      _ = a^5 := by rw [h1]; dsimp [D]; ring
      _ ≤ b := hb
  have hdeg : D + ((a-1)*D) = a*D := by
    calc
      _ = (a-1+1)*D := by ring
      _ = _ := by rw [h1]
  obtain ⟨w, hw⟩ := peeling
  have H := assemble (U := U a) N T D ((a-1)*D) b w hD hbound hw
    (fun s v => by rw [hdeg]; exact padding (w s) v)
    (fun r _ t => if t = r then 1 else 0)
  have basis_L (i r : Fin a) :
      L i (fun t => if t = r then 1 else 0) = MvPolynomial.X (i,r) := by
    simp [L, apply_ite, ite_mul]
  simpa only [T, basis_L, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using H

end
end DiagLarge



end Problem
