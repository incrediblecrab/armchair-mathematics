```lean
namespace FracPack

def comp {I K : Type} (f : (I → Bool) → Bool)
    (g : (K → Bool) → Bool) (z : I × K → Bool) : Bool :=
  f (fun i => g (fun k => z (i,k)))

theorem sens_comp_le {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (g : (K → Bool) → Bool) :
    sensitivity (comp f g) ≤ sensitivity f * sensitivity g := by
  classical
  unfold sensitivity at ⊢
  apply Finset.sup_le
  intro z _
  let Y (i : I) := fun k : K => z (i,k)
  let X := fun i => g (Y i)
  let U := Finset.univ.filter fun i => f (flip X {i}) ≠ f X
  let V := fun i => Finset.univ.filter fun k => g (flip (Y i) {k}) ≠ g (Y i)
  let T := fun i => (V i).image (Prod.mk i)
  have incl : (Finset.univ.filter fun p => comp f g (flip z {p}) ≠ comp f g z)
      ⊆ U.biUnion T := by
    rintro ⟨i,k⟩ hp
    have hc := (Finset.mem_filter.mp hp).2
    change f (fun a => g (fun t => flip z {(i,k)} (a,t))) ≠ f X at hc
    have row (a : I) :
        (fun t => flip z {(i,k)} (a,t)) =
        if a = i then flip (Y a) {k} else Y a := by
      by_cases ha : a = i
      · subst a
        funext t
        simp [flip,Y]
      · funext t
        simp [flip,Y,ha]
    have inner : g (flip (Y i) {k}) ≠ g (Y i) := by
      intro he
      apply hc
      apply congrArg f
      funext a
      rw [row]
      by_cases ha : a = i
      · subst a
        simpa [X] using he
      · simp [ha,X]
    have opp : ∀ a b : Bool, a ≠ b → a = !b := by decide
    have outer : (fun a => g (fun t => flip z {(i,k)} (a,t))) =
        flip X {i} := by
      funext a
      rw [row]
      by_cases ha : a = i
      · subst a
        simpa only [if_true, flip, Finset.mem_singleton_self, X] using
          opp _ _ inner
      · simp [flip,ha,X]
    rw [outer] at hc
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩, ?_⟩
    exact Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,inner⟩,rfl⟩
  have hU : U.card ≤ sensitivity f :=
    Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ X)
  have hV (i : I) : (V i).card ≤ sensitivity g :=
    Finset.le_sup (f := sensitivityAt g) (Finset.mem_univ (Y i))
  change _ ≤ sensitivity f * sensitivity g
  calc
    sensitivityAt (comp f g) z ≤ (U.biUnion T).card := Finset.card_le_card incl
    _ ≤ ∑ i ∈ U, (T i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ U, sensitivity g :=
      Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (hV i)
    _ = U.card * sensitivity g := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hU

#check Fintype.card_congr
#check Finset.card_bij
#check Finset.le_sup
#check Finset.sup_le
#check Finset.card_image_of_injective
#check Fintype.card_prod
#check Fintype.card_subtype_compl
#check Finset.card_univ
#check Equiv.prodCongr
#check Fin.divNat
#check Fin.modNat
#check finProdFinEquiv
#check exists_nat_gt
#check one_add_mul_le_pow
end FracPack
```
