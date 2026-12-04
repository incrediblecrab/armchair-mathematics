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
      simp [b]; abel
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

private theorem average_raw {α : Type*} [j : Fintype α] (k : Fintype α) (g : α → ℝ) :
    average g = ((@Fintype.card α k : ℕ) : ℝ)⁻¹ * (@Finset.univ α k).sum g := by
  have he : k = j := Subsingleton.elim _ _
  subst k
  rfl

private theorem coeff_single_raw {n : ℕ} (j : Fintype (Cube (Fin n)))
    (f : Cube (Fin n) → ℝ) (i : Fin n) :
    fourierCoeff f {i} = ((@Fintype.card _ j : ℕ) : ℝ)⁻¹ *
      (@Finset.univ _ j).sum (fun x => f x * sign (x i)) := by
  unfold fourierCoeff
  rw [average_raw j]
  simp only [character, Finset.prod_singleton]

theorem singleton_le_walk {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f) :
    singletonSum f ≤ (Fintype.card (Cube (Fin n)) : ℝ)⁻¹ *
      ((∑ x : Cube (Fin n), |score x| : ℤ) : ℝ) := by
  have sc (x : Cube (Fin n)) : (score x : ℝ) = ∑ i, sign (x i) := by
    rw [score, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases h : x i <;> simp [sign]
  unfold singletonSum
  simp_rw [coeff_single_raw (inferInstance : Fintype (Cube (Fin n)))]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.sum_comm, Int.cast_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.mul_sum, ← sc x, Int.cast_abs]
  rcases hf x with hx | hx
  · rw [hx, neg_one_mul]
    exact neg_le_abs _
  · rw [hx, one_mul]
    exact le_abs_self _

def walkAbs : ℕ → ℤ → ℤ
  | 0, t => |t|
  | n+1, t => walkAbs n (t-1) + walkAbs n (t+1)

theorem score_walk (n : ℕ) (t : ℤ) :
    ∑ x : Cube (Fin n), |t + score x| = walkAbs n t := by
  induction n generalizing t with
  | zero => simp [score, walkAbs]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    have cs (b : Bool) (x : Cube (Fin n)) :
        score (e (b,x)) = (if b then -1 else 1) + score x := by
      unfold score
      rw [Fin.sum_univ_succ]
      simp [e, Fin.consEquiv]
    rw [← e.sum_comp (fun x => |t + score x|), Fintype.sum_prod_type, Fintype.sum_bool]
    simp [cs, ← add_assoc, ih, walkAbs, sub_eq_add_neg]

set_option maxHeartbeats 2000000 in
private theorem walk18 : walkAbs 18 0 = 875160 := by decide +kernel

theorem flat18_barrier {G : Type*} [AddCommGroup G] [Fintype G]
    (f : Cube (Fin 18) → ℝ) (hf : IsBoolean f)
    (o : Fin 18 → ZMod 2) (T : G →+ (Fin 18 → ZMod 2)) (hT : Function.Injective T)
    (hG : 4096 ≤ Fintype.card G) (h : ∀ a, fourierCoeff f (mask (o + T a)) ≠ 0) :
    singletonSum f < Real.sqrt (fourierDegree f) := by
  have hd : 12 ≤ fourierDegree f := by
    by_contra! hn
    have he := (hG.trans (flat_degree f o T hT h)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show fourierDegree f ≤ 11 by omega))
    norm_num at he
  have hw := singleton_le_walk f hf
  have hs : ∑ x : Cube (Fin 18), |score x| = 875160 := by
    simpa only [zero_add, walk18] using score_walk 18 0
  rw [hs] at hw
  have hc : Fintype.card (Cube (Fin 18)) = 262144 := by
    simp [Cube, Fintype.card_fun]
    <;> norm_num
  rw [hc] at hw
  calc
    _ ≤ _ := hw
    _ < Real.sqrt 12 := by
      have hh := Real.sq_sqrt (show (0:ℝ) ≤ 12 by norm_num)
      nlinarith [Real.sqrt_nonneg (12:ℝ)]
    _ ≤ _ := Real.sqrt_le_sqrt (by exact_mod_cast hd)

end XorFlat
```
