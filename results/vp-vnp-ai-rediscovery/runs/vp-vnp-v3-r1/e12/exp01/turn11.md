```lean
namespace AscentReplay

private noncomputable abbrev coeff {V R : Type} [CommSemiring R]
    (d : V →₀ ℕ) (p : MvPolynomial V R) : R := p.coeff d

theorem support_sum_replay {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    (∑ e : Fin r → Bool, plugBits e p) =
      ∑ d ∈ p.support, if ∀ i, d (.inr i) ≠ 0 then
        plugBits (fun _ => true) (monomial d (coeff d p)) else 0 := by
  classical
  calc
    _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support, plugBits e (monomial d (coeff d p)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← map_sum]
      exact congrArg (plugBits e) p.as_sum
    _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool, plugBits e (monomial d (coeff d p)) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => sum_plugBits_monomial d (coeff d p)

theorem degree_lt_replay {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (hp : p.totalDegree < r) :
    (∑ e : Fin r → Bool, plugBits e p) = 0 := by
  classical
  rw [support_sum_replay]
  apply Finset.sum_eq_zero
  intro d hd
  apply if_neg
  intro hall
  exact (Nat.not_le_of_lt hp) ((arity_le_exponent_sum d hall).trans (le_totalDegree hd))

section

variable (up : ∀ {K L : Type} [Field K] [Field L] [Algebra K L],
  VP K = VNP K → VP L = VNP L)

theorem strict_descends_of_ascent {K L : Type} [Field K] [Field L] [Algebra K L]
    (hL : VP L ⊂ VNP L) : VP K ⊂ VNP K := by
  refine ⟨vp_subset_vnp K, fun hrev => ?_⟩
  have he := up (K := K) (L := L) (Set.Subset.antisymm (vp_subset_vnp K) hrev)
  exact hL.2 he.ge

theorem P_iff_algClosed_of_ascent :
    P ↔ ∀ (F : Type) [Field F] [IsAlgClosed F], VP F ⊂ VNP F := by
  constructor
  · intro h F _ _
    exact h F
  · intro h K _
    exact strict_descends_of_ascent up (K := K) (h (AlgebraicClosure K))

theorem notP_iff_algClosed_collapse_of_ascent :
    ¬ P ↔ ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F), VP F = VNP F := by
  constructor
  · intro hn
    obtain ⟨K, hK, he⟩ := notP_iff_field_eq.mp hn
    letI : Field K := hK
    exact ⟨AlgebraicClosure K, inferInstance, inferInstance,
      up (K := K) (L := AlgebraicClosure K) he⟩
  · rintro ⟨F, hF, _, he⟩
    exact notP_iff_field_eq.mpr ⟨F, hF, he⟩

end
end AscentReplay
```
