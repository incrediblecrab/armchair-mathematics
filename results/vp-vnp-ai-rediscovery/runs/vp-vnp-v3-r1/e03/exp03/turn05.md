```lean
namespace RootSplit

abbrev I (n : ℕ) := Fin (n + 1)
abbrev E (n : ℕ) := Option (Option (Fin n))
abbrev V (n : ℕ) := Option (I n)

def cycleEdge {n : ℕ} (τ : Equiv.Perm (I n)) : E n → Option (I n) × Option (I n)
  | none => (none, some (τ 0))
  | some none => (some (τ (Fin.last n)), none)
  | some (some i) => (some (τ i.castSucc), some (τ i.succ))

noncomputable def rootedCyclePoly (R : Type) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Option (I n) × Option (I n)) R :=
  ∑ τ : Equiv.Perm (I n), ∏ e : E n, X (cycleEdge τ e)

def optFirst (k : ℕ) : Option (Fin k) ≃ Fin (k + 1) where
  toFun := fun o => o.elim 0 Fin.succ
  invFun := Fin.cases none some
  left_inv := by rintro (_ | i) <;> simp
  right_inv := by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

def optLast (k : ℕ) : Option (Fin k) ≃ Fin (k + 1) where
  toFun := fun o => o.elim (Fin.last k) Fin.castSucc
  invFun := Fin.lastCases none some
  left_inv := by rintro (_ | i) <;> simp
  right_inv := by intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

def bookends (k : ℕ) : Option (Option (Fin k)) ≃ Fin (k+2) :=
  (optLast k).optionCongr.trans (optFirst (k+1))

def nextPos (k : ℕ) : Equiv.Perm (Fin (k+1)) :=
  (optLast k).symm.trans (optFirst k)

theorem nextPos_last (k : ℕ) : nextPos k (Fin.last k) = 0 := by
  simp [nextPos, optFirst, optLast]

theorem nextPos_castSucc {k : ℕ} (i : Fin k) : nextPos k i.castSucc = i.succ := by
  simp [nextPos, optFirst, optLast]

def cycleOrder {n : ℕ} (τ : Equiv.Perm (I n)) : Fin (n+2) ≃ V n :=
  (optFirst (n+1)).symm.trans τ.optionCongr

def cycleSucc {n : ℕ} (τ : Equiv.Perm (I n)) : Equiv.Perm (V n) :=
  (cycleOrder τ).permCongr (nextPos (n+1))

theorem succ_order {n : ℕ} (τ : Equiv.Perm (I n)) (i : Fin (n+2)) :
    cycleSucc τ (cycleOrder τ i) = cycleOrder τ (nextPos (n+1) i) := by
  simp [cycleSucc, Equiv.permCongr_apply]

def orbit {n : ℕ} (σ : Equiv.Perm (V n)) (i : Fin (n+2)) : V n :=
  (σ : V n → V n)^[i.val] none

theorem orbit_succ {n : ℕ} (σ : Equiv.Perm (V n)) (i : Fin (n+1)) :
    orbit σ i.succ = σ (orbit σ i.castSucc) := by
  exact Function.iterate_succ_apply' _ _ _

theorem orbit_cycleSucc {n : ℕ} (τ : Equiv.Perm (I n)) (i : Fin (n+2)) :
    orbit (cycleSucc τ) i = cycleOrder τ i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => rw [orbit_succ, ih, succ_order, nextPos_castSucc]

theorem cycleSucc_injective {n : ℕ} : Function.Injective (@cycleSucc n) := by
  intro τ υ h
  apply Equiv.ext
  intro i
  have hh := congrArg (fun σ : Equiv.Perm (V n) => orbit σ i.succ) h
  change orbit (cycleSucc τ) i.succ = orbit (cycleSucc υ) i.succ at hh
  rw [orbit_cycleSucc, orbit_cycleSucc] at hh
  exact Option.some.inj hh

theorem rooted_order_exists {n : ℕ} (b : Fin (n+2) ≃ V n) (h0 : b 0 = none) :
    ∃ τ : Equiv.Perm (I n), cycleOrder τ = b := by
  let f := fun i : I n => (b i.succ).getD 0
  have hf (i : I n) : b i.succ = some (f i) := by
    cases he : b i.succ with
    | none => exact (Fin.succ_ne_zero i (b.injective (he.trans h0.symm))).elim
    | some j => simp [f, he]
  have hi : Function.Injective f := by
    intro i j h
    exact Fin.succ_injective _ (b.injective ((hf i).trans ((congrArg some h).trans (hf j).symm)))
  let τ : Equiv.Perm (I n) := Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩
  refine ⟨τ, Equiv.ext fun i => ?_⟩
  exact Fin.cases h0.symm (fun j => (hf j).symm) i

theorem orbit_bijective_iff {n : ℕ} (σ : Equiv.Perm (V n)) :
    Function.Bijective (orbit σ) ↔ ∃ τ : Equiv.Perm (I n), cycleSucc τ = σ := by
  constructor
  · intro h
    let b : Fin (n+2) ≃ V n := Equiv.ofBijective (orbit σ) h
    have hb (i : Fin (n+1)) : σ (b i.castSucc) = b i.succ := (orbit_succ σ i).symm
    have hlast : σ (b (Fin.last (n+1))) = b 0 := by
      obtain ⟨i, hi⟩ := b.surjective (σ (b (Fin.last (n+1))))
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Eq.symm
      · intro hj
        have hh := b.injective (σ.injective ((hb j).trans hj))
        exact (j.isLt.ne (congrArg Fin.val hh)).elim
    obtain ⟨τ, hτ⟩ := rooted_order_exists b rfl
    refine ⟨τ, Equiv.ext fun v => ?_⟩
    obtain ⟨i, rfl⟩ := b.surjective v
    rw [← hτ, succ_order, hτ]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [nextPos_last]
      exact hlast.symm
    · rw [nextPos_castSucc]
      exact (hb j).symm
  · rintro ⟨τ, rfl⟩
    have he : orbit (cycleSucc τ) = ⇑(cycleOrder τ) := funext (orbit_cycleSucc τ)
    rw [he]
    exact (cycleOrder τ).bijective

noncomputable def hamCyclePoly (R : Type) [CommSemiring R] (n : ℕ) :
    MvPolynomial (V n × V n) R := by
  classical
  exact ∑ σ ∈ (Finset.univ.filter (fun σ : Equiv.Perm (V n) => Function.Bijective (orbit σ))),
    ∏ v : V n, X (v, σ v)

theorem hamCycle_eq_rooted (R : Type) [CommSemiring R] (n : ℕ) :
    hamCyclePoly R n = rootedCyclePoly R n := by
  classical
  have hc : Finset.univ.filter (fun σ : Equiv.Perm (V n) => Function.Bijective (orbit σ)) =
      Finset.univ.image (@cycleSucc n) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact orbit_bijective_iff σ
  unfold hamCyclePoly
  rw [hc, Finset.sum_image (fun _ _ _ _ h => cycleSucc_injective h)]
  apply Finset.sum_congr rfl
  intro τ _
  let f := fun v : V n => (X (v, cycleSucc τ v) : MvPolynomial (V n × V n) R)
  calc
    _ = ∏ e : E n, f (((bookends n).trans (cycleOrder τ)) e) :=
      (((bookends n).trans (cycleOrder τ)).prod_comp f).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro e _
      change X (cycleOrder τ (bookends n e), cycleSucc τ (cycleOrder τ (bookends n e))) = _
      rw [succ_order]
      apply congrArg X
      rcases e with _ | (_ | i)
      · change (_, cycleOrder τ (nextPos (n+1) ((0 : Fin (n+1)).castSucc))) = _
        rw [nextPos_castSucc]
        rfl
      · change (_, cycleOrder τ (nextPos (n+1) (Fin.last (n+1)))) = _
        rw [nextPos_last]
        rfl
      · change (_, cycleOrder τ (nextPos (n+1) i.succ.castSucc)) = _
        rw [nextPos_castSucc]
        rfl

end RootSplit
```
