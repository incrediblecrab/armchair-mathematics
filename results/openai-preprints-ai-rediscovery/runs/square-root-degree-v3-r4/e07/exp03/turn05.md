```lean
namespace XorFlat

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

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

private theorem average_raw {α : Type*} (j k : Fintype α) (g : α → ℝ) :
    @average α j g = ((@Fintype.card α k : ℕ) : ℝ)⁻¹ * (@Finset.univ α k).sum g := by
  have he : k = j := Subsingleton.elim _ _
  subst k
  rfl

private theorem coeff_single_raw {n : ℕ} (j : Fintype (Cube (Fin n)))
    (f : Cube (Fin n) → ℝ) (i : Fin n) :
    fourierCoeff f {i} = ((@Fintype.card _ j : ℕ) : ℝ)⁻¹ *
      (@Finset.univ _ j).sum (fun x => f x * sign (x i)) := by
  unfold fourierCoeff
  simp only [character, Finset.prod_singleton]
  exact average_raw _ j _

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

private theorem walk18 : walkAbs 18 0 = 875160 := by decide +kernel

private theorem walk18_finish (l : ℝ) (d : ℕ) (hd : 12 ≤ d)
    (hl : l ≤ ((262144 : ℕ) : ℝ)⁻¹ * ((875160 : ℤ) : ℝ)) :
    l < Real.sqrt (d : ℝ) := by
  have hnum : ((262144 : ℕ) : ℝ)⁻¹ * ((875160 : ℤ) : ℝ) < Real.sqrt 12 := by
    by_contra! h
    have hh := mul_self_le_mul_self (Real.sqrt_nonneg (12:ℝ)) h
    rw [← sq, Real.sq_sqrt (by norm_num)] at hh
    norm_num at hh
  have hcast : (12 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact lt_of_le_of_lt hl (lt_of_lt_of_le hnum (Real.sqrt_le_sqrt hcast))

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
    simp [Cube] <;> norm_num
  rw [hc] at hw
  exact walk18_finish (singletonSum f) (fourierDegree f) hd hw

namespace Five

abbrev V := Fin 5 → ZMod 2

def dot (s x : V) : ZMod 2 := ∑ i, s i * x i
def bitI (b : ZMod 2) : ℤ := if b = 0 then 0 else 1
def wal (s x : V) : ℤ := 1 - 2 * bitI (dot s x)
def raw (A : Finset V) (s : V) : ℤ :=
  ∑ x : V, (if x ∈ A then (-1:ℤ) else 1) * wal s x

private theorem cast_bit (b : ZMod 2) : ((bitI b : ℤ) : ZMod 2) = b := by
  revert b
  decide +kernel

private theorem wal_sum (s : V) : (∑ x : V, wal s x) = if s = 0 then 32 else 0 := by
  revert s
  decide +kernel

theorem raw_exact (A : Finset V) (s : V) :
    raw A s = (if s = 0 then 32 else 0) - 2 * (A.card : ℤ) +
      4 * ∑ x ∈ A, bitI (dot s x) := by
  have row (x : V) : (if x ∈ A then (-1:ℤ) else 1) * wal s x =
      wal s x - (if x ∈ A then 2 * wal s x else 0) := by
    split_ifs <;> ring
  have filt : Finset.univ.filter (fun x : V => x ∈ A) = A := by ext; simp
  calc
    _ = (∑ x : V, wal s x) - ∑ x ∈ A, 2 * wal s x := by
      simp only [raw, row, Finset.sum_sub_distrib, ← Finset.sum_filter, filt]
    _ = _ := by
      rw [wal_sum]
      simp only [wal, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      ring

private theorem dot_sum (s : V) (A : Finset V) :
    (∑ x ∈ A, dot s x) = dot s (∑ x ∈ A, x) := by
  simp only [dot, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem odd_support (A : Finset V) (hA : A.card % 2 = 1) (s : V) : raw A s ≠ 0 := by
  have hk : (A.card : ℤ) = 2 * ((A.card / 2 : ℕ) : ℤ) + 1 := by
    exact_mod_cast (show A.card = 2 * (A.card / 2) + 1 by omega)
  rw [raw_exact]
  split_ifs <;> omega

theorem even_support (A : Finset V) (k : ℕ) (hA : A.card = 2 * k)
    (s : V) (hn : dot s (∑ x ∈ A, x) ≠ (k : ZMod 2)) : raw A s ≠ 0 := by
  intro hz
  rw [raw_exact] at hz
  have hk : (A.card : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hA
  have hc : ((∑ x ∈ A, bitI (dot s x) : ℤ) : ZMod 2) = dot s (∑ x ∈ A, x) := by
    simp only [Int.cast_sum, cast_bit, dot_sum]
  apply hn
  rw [← hc]
  by_cases h : s = 0
  · rw [if_pos h] at hz
    have hh : (∑ x ∈ A, bitI (dot s x)) = (k : ℤ) - 8 := by omega
    rw [hh, Int.cast_sub, show ((8 : ℤ) : ZMod 2) = 0 by decide, sub_zero] <;> simp
  · rw [if_neg h] at hz
    have hh : (∑ x ∈ A, bitI (dot s x)) = (k : ℤ) := by omega
    rw [hh] <;> simp

def heavy : Finset V := Finset.univ.filter fun x : V => 4 ≤ (mask x).card

private theorem heavy_spec : heavy.card = 6 ∧ dot 1 (∑ x ∈ heavy, x) = 1 := by
  decide +kernel

private theorem triple_spec (x : V) (ht : (mask x).card = 3) : dot 1 x = 1 := by
  revert x
  decide +kernel

theorem tie_witness (D : Finset V) (ht : ∀ x ∈ D, (mask x).card = 3) :
    (∀ s, raw (heavy ∪ D) s ≠ 0) ∨
    ∃ (v : V) (k : ℕ), v ≠ 0 ∧
      ∀ s, dot s v ≠ (k : ZMod 2) → raw (heavy ∪ D) s ≠ 0 := by
  have dis : Disjoint heavy D := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have h₁ : 4 ≤ (mask x).card := (Finset.mem_filter.mp hx).2
    have h₂ := ht x hx'
    omega
  by_cases he : (heavy ∪ D).card % 2 = 0
  · let k := (heavy ∪ D).card / 2
    have hk : (heavy ∪ D).card = 2 * k := by dsimp [k]; omega
    refine Or.inr ⟨∑ x ∈ heavy ∪ D, x, k, ?_, even_support _ _ hk⟩
    have hcard := Finset.card_union_of_disjoint dis
    rw [heavy_spec.1] at hcard
    have heq : D.card + 6 = k + k := by omega
    have hz := congrArg (fun n : ℕ => (n : ZMod 2)) heq
    have hs (b : ZMod 2) : b + b = 0 := by revert b; decide +kernel
    have hp : (D.card : ZMod 2) = 0 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, show (6 : ZMod 2) = 0 by decide,
        add_zero, hs] using hz
    have sm : (∑ x ∈ D, dot 1 x) = (D.card : ZMod 2) := by
      calc
        _ = ∑ _x ∈ D, (1 : ZMod 2) := Finset.sum_congr rfl fun x hx => triple_spec x (ht x hx)
        _ = _ := by simp
    have hd : dot 1 (∑ x ∈ heavy ∪ D, x) = 1 := by
      rw [← dot_sum, Finset.sum_union dis, dot_sum 1 heavy, heavy_spec.2, sm, hp, add_zero]
    intro hv
    rw [hv] at hd
    simp [dot] at hd
  · exact Or.inl (odd_support _ (by omega))

def row (v : V) : V →+ ZMod 2 where
  toFun x := dot x v
  map_zero' := by simp [dot]
  map_add' x y := by simp [dot, add_mul, Finset.sum_add_distrib]

def oddMask (x : V) : V × ZMod 2 := (x, 1 + row 1 x)

private theorem hasOrigin : ∀ v : V, v ≠ 0 → ∀ b : ZMod 2, ∃ o : V, dot o v ≠ b := by
  decide +kernel

private theorem kernelSize : ∀ v : V, 16 ≤ Fintype.card {x : V // dot x v = 0} := by
  decide +kernel

def push (v : V) : (Fin 3 → (row v).ker) →+ (Fin 3 → V × ZMod 2) where
  toFun y j := ((y j : V), row 1 (y j : V))
  map_zero' := by
    funext j
    apply Prod.ext
    · rfl
    · exact (row 1).map_zero
  map_add' x y := by
    funext j
    apply Prod.ext
    · rfl
    · exact (row 1).map_add (x j : V) (y j : V)

private theorem push_inj (v : V) : Function.Injective (push v) := by
  intro x y h
  funext j
  apply Subtype.ext
  exact congrArg Prod.fst (congrFun h j)

private theorem shifted_push (v o : V) (y : Fin 3 → (row v).ker) :
    (fun _ : Fin 3 => oddMask o) + push v y = fun j => oddMask (o + (y j : V)) := by
  funext j
  apply Prod.ext
  · rfl
  · change (1 + row 1 o) + row 1 (y j : V) = 1 + row 1 (o + (y j : V))
    rw [map_add, add_assoc]

theorem recoded_product_barrier (D : Finset V) (ht : ∀ x ∈ D, (mask x).card = 3)
    (R : (Fin 3 → V × ZMod 2) →+ (Fin 18 → ZMod 2)) (hR : Function.Injective R)
    (f : Cube (Fin 18) → ℝ) (hf : IsBoolean f)
    (hF : ∀ u : Fin 3 → V, (∀ j, raw (heavy ∪ D) (u j) ≠ 0) →
      fourierCoeff f (mask (R (fun j => oddMask (u j)))) ≠ 0) :
    singletonSum f < Real.sqrt (fourierDegree f) := by
  classical
  obtain ⟨v, o, hs⟩ : ∃ v o : V, ∀ x : V, row v x = 0 → raw (heavy ∪ D) (o+x) ≠ 0 := by
    rcases tie_witness D ht with h | ⟨v, k, hv, h⟩
    · exact ⟨0, 0, fun x _ => h _⟩
    · obtain ⟨o, ho⟩ := hasOrigin v hv (k : ZMod 2)
      refine ⟨v, o, fun x hx => h _ ?_⟩
      change row v (o + x) ≠ (k : ZMod 2)
      rw [map_add, hx, add_zero]
      exact ho
  have hk : 16 ≤ Fintype.card (row v).ker :=
    (kernelSize v).trans_eq (Fintype.card_congr
      (show {x : V // dot x v = 0} ≃ (row v).ker from Equiv.refl _))
  apply flat18_barrier f hf (R (fun _ => oddMask o)) (R.comp (push v))
    (hR.comp (push_inj v))
  · rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_left hk 3
  · intro y
    change fourierCoeff f (mask (R (fun _ => oddMask o) + R (push v y))) ≠ 0
    rw [← map_add, shifted_push]
    exact hF _ (fun j => hs (y j) (y j).property)

end Five
end XorFlat
```
