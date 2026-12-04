```lean
namespace Ascent
noncomputable section

variable {V W K L : Type} [Field K] [Field L]

def stretch : MvPolynomial V L →+* Polynomial (MvPolynomial V L) :=
  eval₂Hom (Polynomial.C.comp (MvPolynomial.C : L →+* MvPolynomial V L))
    (fun v => Polynomial.C (X v) * Polynomial.X)

theorem stretch_eval_one (p : MvPolynomial V L) :
    Polynomial.eval 1 (stretch p) = p := by
  have h : (Polynomial.evalRingHom 1).comp (stretch (V := V) (L := L)) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [stretch]
  exact DFunLike.congr_fun h p

theorem stretch_natDegree (p : MvPolynomial V L) :
    (stretch p).natDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [stretch, eval₂Hom_monomial]
  apply Polynomial.natDegree_mul_le.trans
  simp only [RingHom.comp_apply, Polynomial.natDegree_C, zero_add]
  change (∏ v ∈ d.support, (Polynomial.C (X v : MvPolynomial V L) * Polynomial.X) ^ d v).natDegree ≤ _
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ v ∈ d.support, d v := by
      apply Finset.sum_le_sum
      intro v _
      apply Polynomial.natDegree_pow_le.trans
      have h : (Polynomial.C (X v : MvPolynomial V L) * Polynomial.X).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by simp)
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (d v) h
    _ ≤ p.totalDegree := le_totalDegree hd

theorem reconstruct (p : MvPolynomial V L) (d : ℕ) (hd : p.totalDegree ≤ d) :
    ∑ j ∈ Finset.range (d+1), (stretch p).coeff j = p := by
  have hn := (stretch_natDegree p).trans hd
  calc
    _ = ∑ j ∈ Finset.range ((stretch p).natDegree+1), (stretch p).coeff j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
      intro j _ hj
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      simp only [Finset.mem_range] at hj
      omega
    _ = p := by simpa [Polynomial.eval_eq_sum_range] using stretch_eval_one p

theorem computes_project (ψ : MvPolynomial W K →+* MvPolynomial V L)
    (hx : ∀ w, (∃ v, ψ (X w) = X v) ∨ ∃ c, ψ (X w) = C c)
    (hc : ∀ a, ∃ c, ψ (C a) = C c)
    {p : MvPolynomial W K} {s : ℕ} (hp : Computes p s) : Computes (ψ p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => ψ (l i), ?_, k, hk, congrArg ψ hout⟩
  intro t ht
  rcases hl t ht with ⟨w, hw⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
  · rw [hw]
    rcases hx w with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl (ha ▸ hc a))
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [he]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [he]⟩))

variable [Algebra K L] {s r : ℕ}

def specialize (θ : Fin s → L) : MvPolynomial (V ⊕ Fin s) K →+* MvPolynomial V L :=
  eval₂Hom (C.comp (algebraMap K L)) (Sum.elim X fun i => C (θ i))

def specializeFull (θ : Fin s → L) :
    MvPolynomial ((V ⊕ Fin s) ⊕ Fin r) K →+* MvPolynomial (V ⊕ Fin r) L :=
  eval₂Hom (C.comp (algebraMap K L))
    (Sum.elim (Sum.elim (fun v => X (.inl v)) (fun i => C (θ i))) (fun b => X (.inr b)))

def bits (R : Type) [Field R] {U : Type} (e : Fin r → Bool) :
    MvPolynomial (U ⊕ Fin r) R →ₐ[R] MvPolynomial U R :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

theorem specialize_bits_comm (θ : Fin s → L) (e : Fin r → Bool) :
    (specialize (V := V) (K := K) θ).comp (bits K e).toRingHom =
      (bits L e).toRingHom.comp (specializeFull θ) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [bits, specialize, specializeFull]
  · rintro ((v | i) | b)
    · simp [bits, specialize, specializeFull]
    · simp [bits, specialize, specializeFull]
    · cases h : e b <;> simp [bits, specialize, specializeFull, h]

theorem specialize_boolean_sum (θ : Fin s → L)
    (p : MvPolynomial ((V ⊕ Fin s) ⊕ Fin r) K) :
    specialize θ (∑ e : Fin r → Bool, bits K e p) =
      ∑ e : Fin r → Bool, bits L e (specializeFull θ p) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun e _ => DFunLike.congr_fun (specialize_bits_comm θ e) p

#check MvPolynomial.totalDegree_finsetProd
#check MvPolynomial.totalDegree_finsetSum
#check MvPolynomial.totalDegree_pow
#check MvPolynomial.totalDegree_eval₂_le
#check MvPolynomial.totalDegree_C
#check MvPolynomial.totalDegree_zero

end
end Ascent
```
