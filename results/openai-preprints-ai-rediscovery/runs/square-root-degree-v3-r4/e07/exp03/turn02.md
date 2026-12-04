```lean
namespace XorFlat

def mask {ι : Type*} [Fintype ι] (u : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter fun i => u i ≠ 0

theorem maximal_support {G ι : Type*} [AddCommGroup G] [Fintype G] [Fintype ι]
    (o : ι → ZMod 2) (T : G →+ (ι → ZMod 2)) (hT : Function.Injective T) :
    ∃ a : G, Fintype.card G ≤ 2 ^ (mask (o + T a)).card := by
  classical
  let m (g : G) := mask (o + T g)
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset G)
    (fun g => (m g).card) Finset.univ_nonempty
  have hinj : Function.Injective (fun x : G => fun i : ↥(m a) => T x i.val) := by
    intro x y he
    let b := a + (x - y)
    have hval (i : ι) :
        (o + T b) i = (o + T a) i + (T x i - T y i) := by
      simp [b] <;> abel
    have same (i : ι) (hi : i ∈ m a) : (o + T b) i = (o + T a) i := by
      have hh : T x i = T y i := congrFun he ⟨i, hi⟩
      simp [hval i, hh]
    have sub : m a ⊆ m b := by
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [same i hi]
      exact (Finset.mem_filter.mp hi).2
    have eqm : m a = m b := Finset.eq_of_subset_of_card_le sub (ha b (Finset.mem_univ _))
    apply hT
    funext i
    by_cases hi : i ∈ m a
    · exact congrFun he ⟨i, hi⟩
    · have hn : i ∉ m b := eqm ▸ hi
      have hz : (o + T a) i = 0 := by simpa [m, mask] using hi
      have hw : (o + T b) i = 0 := by simpa [m, mask] using hn
      have hv := hval i
      rw [hw, hz, zero_add] at hv
      exact sub_eq_zero.mp hv.symm
  refine ⟨a, ?_⟩
  simpa [Fintype.card_fun, ZMod.card, m] using Fintype.card_le_of_injective _ hinj

theorem flat_degree {G ι : Type*} [AddCommGroup G] [Fintype G] [Fintype ι]
    (f : Cube ι → ℝ) (o : ι → ZMod 2) (T : G →+ (ι → ZMod 2))
    (hT : Function.Injective T) (h : ∀ a, fourierCoeff f (mask (o + T a)) ≠ 0) :
    Fintype.card G ≤ 2 ^ fourierDegree f := by
  classical
  obtain ⟨a, ha⟩ := maximal_support o T hT
  have hd : (mask (o + T a)).card ≤ fourierDegree f :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a⟩)
  exact ha.trans (Nat.pow_le_pow_right (by decide) hd)

def score {n : ℕ} (x : Cube (Fin n)) : ℤ :=
  ∑ i, if x i then (-1 : ℤ) else 1

theorem singleton_le_walk {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f) :
    singletonSum f ≤ (Fintype.card (Cube (Fin n)) : ℝ)⁻¹ *
      ((∑ x : Cube (Fin n), |score x| : ℤ) : ℝ) := by
  classical
  have sc (x : Cube (Fin n)) : (score x : ℝ) = ∑ i, sign (x i) := by
    rw [score, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases h : x i <;> simp [sign, h]
  calc
    singletonSum f = (Fintype.card (Cube (Fin n)) : ℝ)⁻¹ *
        ∑ x, f x * (score x : ℝ) := by
      simp only [singletonSum, fourierCoeff, average, character, Finset.prod_singleton,
        ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      simp_rw [sc, Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Int.cast_sum]
      apply Finset.sum_le_sum
      intro x _
      rw [Int.cast_abs]
      rcases hf x with hx | hx
      · rw [hx, neg_one_mul]
        exact neg_le_abs _
      · rw [hx, one_mul]
        exact le_abs_self _

#check Fin.consEquiv
#check Equiv.sum_comp
#check Fintype.sum_prod_type
#check Fin.sum_univ_succ
#check Fintype.sum_bool

end XorFlat
```
