```lean
open MvPolynomial

namespace Multisection

abbrev S (n : ℕ) := MvPolynomial (Fin n) ℂ

noncomputable def squareAt {n : ℕ} (i : Fin n) : S n →ₐ[ℂ] S n :=
  aeval fun j => if j = i then X j ^ 2 else X j

theorem squareAt_X {n : ℕ} (i j : Fin n) :
    squareAt i (X j) = if j = i then X j ^ 2 else X j := aeval_X _ _

theorem squareAt_injective {n : ℕ} (i : Fin n) : Function.Injective (squareAt i) := by
  classical
  intro p q hpq
  apply MvPolynomial.funext
  intro x
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x i) (by decide : 0 < 2)
  let y := Function.update x i z
  have he : (aeval y).comp (squareAt i) = aeval x := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases h : j = i
    · subst j
      simp [squareAt_X, y, hz]
    · simp [squareAt_X, y, h]
  exact (DFunLike.congr_fun he p).symm.trans
    ((congrArg (aeval y) hpq).trans (DFunLike.congr_fun he q))

theorem squareAt_normal {n : ℕ} (i : Fin n) (p : S n) :
    ∃ a b : S n, p = squareAt i a + squareAt i b * X i := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨C c, 0, by simp [show squareAt i (C c) = C c from (squareAt i).commutes c]⟩
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨c, d, rfl⟩ := hq
    exact ⟨a+c, b+d, by simp only [map_add]; ring⟩
  | mul_X p j hp =>
    obtain ⟨a, b, rfl⟩ := hp
    by_cases h : j = i
    · subst j
      exact ⟨b * X i, a, by simp [squareAt_X]; ring⟩
    · exact ⟨a * X j, b * X j, by simp [squareAt_X, h]; ring⟩

theorem fixed_iff_square {n : ℕ} (i : Fin n) (s : S n →ₐ[ℂ] S n)
    (hs : ∀ j, s (X j) = if j = i then -X j else X j) (p : S n) :
    s p = p ↔ p ∈ (squareAt i).range := by
  have he : s.comp (squareAt i) = squareAt i := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases h : j = i <;> simp [AlgHom.comp_apply, squareAt_X, h, hs]
  have hfix (a : S n) : s (squareAt i a) = squareAt i a := DFunLike.congr_fun he a
  constructor
  · intro h
    obtain ⟨a, b, hp⟩ := squareAt_normal i p
    rw [hp, map_add, map_mul, hfix, hfix, hs, if_pos rfl] at h
    have hh := add_left_cancel h
    have hz : (2 : S n) * (squareAt i b * X i) = 0 := by linear_combination -hh
    have hz' := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    refine ⟨a, ?_⟩
    change squareAt i a = p
    rw [hp, hz', add_zero]
  · rintro ⟨a, rfl⟩
    exact hfix a

theorem unique_negative {n : ℕ} (N : Finset (Fin n)) (s : S n →ₐ[ℂ] S n)
    (hs : ∀ j, s (X j) = if j ∈ N then -X j else X j)
    (t : S n) (ht : s t = -t) (hd : ∀ j ∈ N, t ∣ X j) :
    ∀ i ∈ N, ∀ j ∈ N, j = i := by
  have he : (aeval (0 : Fin n → ℂ)).comp s = aeval (0 : Fin n → ℂ) := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases h : j ∈ N <;> simp [AlgHom.comp_apply, hs, h]
  have h0 := DFunLike.congr_fun he t
  change aeval (0 : Fin n → ℂ) (s t) = aeval (0 : Fin n → ℂ) t at h0
  rw [ht, map_neg] at h0
  have ht0 : aeval (0 : Fin n → ℂ) t = 0 := by linear_combination -h0 / 2
  let L := fun (k : Fin n) (p : S n) => aeval (0 : Fin n → ℂ) (pderiv k p)
  have hL (k : Fin n) (p : S n) :
      L k (t * p) = (aeval (0 : Fin n → ℂ) p) * L k t := by
    simp only [L, Derivation.leibniz, smul_eq_mul, map_add, map_mul, ht0, zero_mul,
      zero_add]
  have hX (k l : Fin n) : L k (X l) = if l = k then 1 else 0 := by
    by_cases h : l = k <;> simp [L, pderiv_X, h]
  intro i hi j hj
  by_contra hji
  obtain ⟨b, hb⟩ := hd i hi
  obtain ⟨c, hc⟩ := hd j hj
  have h₁ := congrArg (L i) hb
  have h₂ := congrArg (L j) hb
  have h₃ := congrArg (L j) hc
  rw [hX, if_pos rfl, hL] at h₁ h₃
  rw [hX, if_neg (Ne.symm hji), hL] at h₂
  rcases mul_eq_zero.mp h₂.symm with hb0 | htj
  · simp [hb0] at h₁
  · simp [htj] at h₃

theorem diagonal_descent {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ}
    (c : A →ₐ[ℂ] S n) (hc : Function.Injective c)
    (t : S n) (ht : t ≠ 0)
    (hn : ∀ p : S n, ∃ a b : A, p = c a + c b * t)
    (s : S n →ₐ[ℂ] S n) (hsc : ∀ a, s (c a) = c a) (hst : s t = -t)
    (N : Finset (Fin n)) (hs : ∀ j, s (X j) = if j ∈ N then -X j else X j) :
    Nonempty (A ≃ₐ[ℂ] S n) := by
  have h2 : (2 : S n) ≠ 0 := by norm_num
  have hfix (p : S n) : s p = p ↔ p ∈ c.range := by
    constructor
    · obtain ⟨a, b, rfl⟩ := hn p
      intro h
      rw [map_add, map_mul, hsc, hsc, hst] at h
      have hh : (2 : S n) * (c b * t) = 0 := by linear_combination -h
      have hz := (mul_eq_zero.mp hh).resolve_left h2
      refine ⟨a, ?_⟩
      change c a = c a + c b * t
      rw [hz, add_zero]
    · rintro ⟨a, rfl⟩
      exact hsc a
  have hd (j : Fin n) (hj : j ∈ N) : t ∣ X j := by
    obtain ⟨a, b, hab⟩ := hn (X j)
    have h := hs j
    rw [if_pos hj, hab, map_add, map_mul, hsc, hsc, hst] at h
    have hh : (2 : S n) * c a = 0 := by linear_combination h
    have hz := (mul_eq_zero.mp hh).resolve_left h2
    exact ⟨c b, by rw [hab, hz, zero_add, mul_comm]⟩
  obtain ⟨i, hi⟩ : ∃ j, j ∈ N := by
    by_contra hem
    have hh (j : Fin n) : j ∉ N := fun hj => hem ⟨j,hj⟩
    have he : s = AlgHom.id ℂ _ := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [hs, hh]
    have hn' : t = -t := by simpa [he] using hst
    have hz : (2 : S n) * t = 0 := by linear_combination hn'
    exact ht ((mul_eq_zero.mp hz).resolve_left h2)
  have hsingle (j : Fin n) : j ∈ N ↔ j = i :=
    ⟨unique_negative N s hs t hst hd i hi j, by rintro rfl; exact hi⟩
  have hsq := fixed_iff_square i s (fun j => by simpa only [hsingle j] using hs j)
  have hr : c.range = (squareAt i).range := by
    ext p
    exact (hfix p).symm.trans (hsq p)
  exact ⟨(AlgEquiv.ofInjective c hc).trans ((Subalgebra.equivOfEq _ _ hr).trans
    (AlgEquiv.ofInjective _ (squareAt_injective i)).symm)⟩

theorem noetherian_hopf {R : Type} [CommRing R] [IsNoetherianRing R]
    (F : R →+* R) (hs : Function.Surjective F) : Function.Injective F := by
  let G : ℕ → (R →+* R) := Nat.rec (RingHom.id R) (fun _ g => F.comp g)
  have hsur (k : ℕ) : Function.Surjective (G k) := by
    induction k with
    | zero => exact Function.surjective_id
    | succ k ih => exact hs.comp ih
  let K := fun k => RingHom.ker (G k)
  obtain ⟨_, ⟨k, rfl⟩, hm⟩ := (inferInstance : WellFoundedGT (Ideal R)).wf.has_min
    (Set.range K) ⟨K 0, 0, rfl⟩
  have hle : K k ≤ K (k+1) := by
    intro p hp
    change G k p = 0 at hp
    change F (G k p) = 0
    rw [hp, map_zero]
  have heq : K k = K (k+1) :=
    (lt_or_eq_of_le hle).resolve_left (hm _ ⟨k+1,rfl⟩)
  intro x y hxy
  obtain ⟨p,hp⟩ := hsur k (x-y)
  have hmem : p ∈ K (k+1) := by
    change F (G k p) = 0
    rw [hp, map_sub, hxy, sub_self]
  rw [← heq] at hmem
  change G k p = 0 at hmem
  exact sub_eq_zero.mp (hp.symm.trans hmem)

end Multisection
```
