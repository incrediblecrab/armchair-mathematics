```lean
namespace FiberParity

abbrev K := ZMod 2
abbrev Bits (r : ℕ) := Fin r → Bool
abbrev WitPoly (r : ℕ) := MvPolynomial (Fin r) K

def val : Bool → K
  | false => 0
  | true => 1

def toBit (z : K) : Bool := decide (z = 1)

theorem val_toBit (z : K) : val (toBit z) = z := by
  fin_cases z <;> decide

theorem factor (z : K) (b : Bool) :
    1 + z + val b = if b = toBit z then 1 else 0 := by
  fin_cases z <;> cases b <;> decide

noncomputable def parity {r k : ℕ} (h : Bits r → Bits k) (b : Bits k) : K := by
  classical
  exact ∑ e : Bits r, if b = h e then 1 else 0

noncomputable def oddImage {r k : ℕ} (h : Bits r → Bits k) : Finset (Bits k) := by
  classical
  exact Finset.univ.filter (fun b => parity h b = 1)

theorem parity_eq_card {r k : ℕ} (h : Bits r → Bits k) (b : Bits k) :
    parity h b = ((Finset.univ.filter (fun e => b = h e)).card : K) := by
  classical
  simp [parity, ← Finset.sum_filter]

theorem compress {r k : ℕ} {A : Type} [AddCommMonoid A] [Module K A]
    (h : Bits r → Bits k) (v : Bits k → A) :
    ∑ e : Bits r, v (h e) = ∑ b ∈ oddImage h, v b := by
  classical
  calc
    _ = ∑ e : Bits r, ∑ b : Bits k, (if b = h e then (1 : K) else 0) • v b := by
      simp [ite_smul]
    _ = ∑ b : Bits k, parity h b • v b := by
      rw [Finset.sum_comm]
      simp [parity, Finset.sum_smul]
    _ = _ := by
      rw [oddImage, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      have hz : parity h b = 0 ∨ parity h b = 1 := by
        generalize parity h b = z
        fin_cases z <;> decide
      rcases hz with hz | hz <;> simp [hz]

noncomputable def bitEval {r : ℕ} (e : Bits r) (p : WitPoly r) : K :=
  eval (fun i => val (e i)) p

noncomputable def encode {r k : ℕ} (h : Fin k → WitPoly r) : Bits r → Bits k :=
  fun e i => toBit (bitEval e (h i))

noncomputable def indicator {r k : ℕ} (h : Fin k → WitPoly r) (b : Bits k) : WitPoly r :=
  ∏ i, (1 + h i + C (val (b i)))

theorem eval_indicator {r k : ℕ} (h : Fin k → WitPoly r) (e : Bits r) (b : Bits k) :
    bitEval e (indicator h b) = if b = encode h e then 1 else 0 := by
  classical
  simp only [bitEval, indicator, map_prod, map_add, map_one, eval_C]
  change (∏ i, (1 + bitEval e (h i) + val (b i))) = _
  simp_rw [factor]
  by_cases hb : b = encode h e
  · subst b
    simp [encode]
  · have hi : ∃ i, b i ≠ encode h e i := by
      by_contra! hn
      exact hb (funext hn)
    obtain ⟨i, hi⟩ := hi
    rw [if_neg hb]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem parity_indicator {r k : ℕ} (h : Fin k → WitPoly r) (b : Bits k) :
    parity (encode h) b = ∑ e : Bits r, bitEval e (indicator h b) := by
  classical
  simp only [parity, eval_indicator]

end FiberParity

#check MvPolynomial.rename_monomial
#check MvPolynomial.totalDegree_mul
#check MvPolynomial.totalDegree_finsetProd
#check MvPolynomial.totalDegree_add
#check MvPolynomial.totalDegree_C
#check MvPolynomial.eval_monomial
#check MvPolynomial.coeff_monomial
#check Finsupp.mapDomain_apply
#check Finsupp.sum_apply
#check Finset.prod_sum
#check Fintype.prod_sum
```
