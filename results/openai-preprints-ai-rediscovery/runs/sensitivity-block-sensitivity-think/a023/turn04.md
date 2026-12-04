```lean
namespace QuietPortPairs

noncomputable def star {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (y : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip y {i}) ≠ f y

def Minimal {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (B : Finset I) : Prop :=
  f (flip x B) ≠ f x ∧ ∀ T ⊆ B, T ≠ B → f (flip x T) = f x

def Quiet {I : Type} [Fintype I] [DecidableEq I] (f : (I → Bool) → Bool)
    (x : I → Bool) (A B : Finset I) : Prop :=
  Disjoint A B ∧
    (star f (flip x A) ∩ B).card + (star f (flip x B) ∩ A).card ≤ 1

private theorem square_budget {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (p : I → ℝ) (w : Bool → ℝ) (L : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hw : ∀ b, 0 < w b) (hL : 0 ≤ L)
    (budget : ∀ y, (∑ i ∈ star f y, p i * w (y i)) ≤ L * w (f y))
    (y : I → Bool) : (∑ i ∈ star f y, p i ^ 2) ≤ L ^ 2 := by
  classical
  have prodW (b : Bool) : w b * w (!b) = w false * w true := by
    cases b <;> simp [mul_comm]
  have opposite {a b : Bool} (h : a ≠ b) : a = !b := by
    cases a <;> cases b <;> simp_all
  have localBound (i : I) (hi : i ∈ star f y) :
      p i ^ 2 * (w false * w true) ≤
        (p i * w (y i)) * (L * w (!(f y))) := by
    have cross := (Finset.mem_filter.mp hi).2
    have back : flip (flip y {i}) {i} = y := by
      funext j
      by_cases e : j = i <;> simp [flip, e]
    have rev : i ∈ star f (flip y {i}) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [back]
      exact Ne.symm cross
    have one : p i * w ((flip y {i}) i) ≤ L * w (f (flip y {i})) :=
      (Finset.single_le_sum (f := fun j => p j * w ((flip y {i}) j))
        (fun j _ => mul_nonneg (hp j) (hw _).le) rev).trans (budget _)
    have val : (flip y {i}) i = !(y i) := by simp [flip]
    rw [val, opposite cross] at one
    calc
      _ = (p i * w (y i)) * (p i * w (!(y i))) := by
        rw [← prodW (y i)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left one (mul_nonneg (hp i) (hw _).le)
  have total : (∑ i ∈ star f y, p i ^ 2) * (w false * w true) ≤
      L ^ 2 * (w false * w true) := calc
    _ = ∑ i ∈ star f y, p i ^ 2 * (w false * w true) := by rw [Finset.sum_mul]
    _ ≤ ∑ i ∈ star f y, (p i * w (y i)) * (L * w (!(f y))) :=
      Finset.sum_le_sum localBound
    _ = (∑ i ∈ star f y, p i * w (y i)) * (L * w (!(f y))) := by
      rw [Finset.sum_mul]
    _ ≤ (L * w (f y)) * (L * w (!(f y))) :=
      mul_le_mul_of_nonneg_right (budget y) (mul_nonneg hL (hw _).le)
    _ = _ := by rw [← prodW (f y)]; ring
  by_contra! h
  exact (not_lt_of_ge total) (mul_lt_mul_of_pos_right h (mul_pos (hw _) (hw _)))

/-- Under a probability law on sensitive blocks, shrink each sampled block
to a minimal one. If coordinate loads are at most `p i ^ 2` and the
colour-weighted port budget is `L`, two independent draws fail the quiet
two-row test with probability at most `L ^ 2`. In particular a strict
normalized seed (`L < 1`) must contain a disjoint quiet pair. -/
theorem quiet_pair_mass {I K : Type} [Fintype I] [Fintype K] [DecidableEq I]
    (f : (I → Bool) → Bool) (x : I → Bool) (A : K → Finset I)
    (pin : ∀ a, f (flip x (A a)) ≠ f x)
    (μ : K → ℝ) (hm : ∀ a, 0 ≤ μ a) (unitMass : ∑ a, μ a = 1)
    (p : I → ℝ) (w : Bool → ℝ) (L : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hw : ∀ b, 0 < w b) (hL : 0 ≤ L)
    (load : ∀ i, (∑ a, if i ∈ A a then μ a else 0) ≤ p i ^ 2)
    (budget : ∀ y, (∑ i ∈ star f y, p i * w (y i)) ≤ L * w (f y)) :
    ∃ B : K → Finset I, (∀ a, B a ⊆ A a ∧ Minimal f x (B a)) ∧
      (∑ a, ∑ b, if Quiet f x (B a) (B b) then 0 else μ a * μ b) ≤ L ^ 2 := by
  classical
  have shrink (a : K) : ∃ B ⊆ A a, Minimal f x B := by
    let V := (A a).powerset.filter fun T => f (flip x T) ≠ f x
    have ha : A a ∈ V :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, pin a⟩
    obtain ⟨B, hb, least⟩ := Finset.exists_min_image V (fun T => T.card) ⟨_, ha⟩
    obtain ⟨sub, changed⟩ := Finset.mem_filter.mp hb
    have inside := Finset.mem_powerset.mp sub
    refine ⟨B, inside, changed, ?_⟩
    intro T ht ne
    by_contra bad
    have mem : T ∈ V :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (ht.trans inside), bad⟩
    exact ne (Finset.eq_of_subset_of_card_le ht (least T mem))
  choose B sub minimal using shrink
  refine ⟨B, fun a => ⟨sub a, minimal a⟩, ?_⟩
  let E (a : K) := star f (flip x (B a))
  have own (a : K) : B a ⊆ E a := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have erase : flip (flip x (B a)) {i} = flip x ((B a).erase i) := by
      funext j
      by_cases e : j = i
      · subst j; simp [flip, hi]
      · simp [flip, e]
    have ne : (B a).erase i ≠ B a :=
      fun h => Finset.notMem_erase i (B a) (h.symm ▸ hi)
    rw [erase, (minimal a).2 _ (Finset.erase_subset _ _) ne]
    exact Ne.symm (minimal a).1
  have smallLoad (i : I) : (∑ b, if i ∈ B b then μ b else 0) ≤ p i ^ 2 := calc
    _ ≤ ∑ b, if i ∈ A b then μ b else 0 := by
      apply Finset.sum_le_sum
      intro b _
      by_cases hb : i ∈ B b
      · simp [hb, sub b hb]
      · by_cases ha : i ∈ A b <;> simp [hb, ha, hm b]
    _ ≤ _ := load i
  let c (a b : K) : ℝ := ((E a ∩ B b).card : ℝ)
  have rowEq (a b : K) :
      μ b * c a b = ∑ i ∈ E a, if i ∈ B b then μ b else 0 := by
    have eq : (E a).filter (fun i => i ∈ B b) = E a ∩ B b := by
      ext i
      simp
    rw [← Finset.sum_filter, eq]
    simp [c, nsmul_eq_mul, mul_comm]
  have rowBound (a : K) : (∑ b, μ b * c a b) ≤ L ^ 2 := calc
    _ = ∑ i ∈ E a, ∑ b, if i ∈ B b then μ b else 0 := by
      simp_rw [rowEq]
      exact Finset.sum_comm
    _ ≤ ∑ i ∈ E a, p i ^ 2 := Finset.sum_le_sum fun i _ => smallLoad i
    _ ≤ _ := square_budget f p w L hp hw hL budget _
  let t (a b : K) := μ a * (μ b * c a b)
  have mean : (∑ a, ∑ b, t a b) ≤ L ^ 2 := calc
    _ = ∑ a, μ a * ∑ b, μ b * c a b := by simp only [t, Finset.mul_sum]
    _ ≤ ∑ a, μ a * L ^ 2 :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (rowBound a) (hm a)
    _ = _ := by rw [← Finset.sum_mul, unitMass, one_mul]
  have nonneg (a b : K) : 0 ≤ t a b := by
    exact mul_nonneg (hm a) (mul_nonneg (hm b) (by dsimp [c]; positivity))
  have point (a b : K) :
      2 * (if Quiet f x (B a) (B b) then 0 else μ a * μ b) ≤ t a b + t b a := by
    by_cases h : Quiet f x (B a) (B b)
    · simpa only [if_pos h, mul_zero] using add_nonneg (nonneg a b) (nonneg b a)
    · have ge : 2 ≤ (E a ∩ B b).card + (E b ∩ B a).card := by
        by_contra! low
        apply h
        refine ⟨Finset.disjoint_left.mpr ?_, (show
          (E a ∩ B b).card + (E b ∩ B a).card ≤ 1 by omega)⟩
        intro i ha hb
        have ab : 0 < (E a ∩ B b).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨own a ha, hb⟩⟩
        have ba : 0 < (E b ∩ B a).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨own b hb, ha⟩⟩
        omega
      have realGe : (2 : ℝ) ≤ c a b + c b a := by
        dsimp only [c]
        exact_mod_cast ge
      rw [if_neg h]
      calc
        _ ≤ (c a b + c b a) * (μ a * μ b) :=
          mul_le_mul_of_nonneg_right realGe (mul_nonneg (hm a) (hm b))
        _ = _ := by dsimp only [t]; ring
  have swap : (∑ a, ∑ b, t b a) = ∑ a, ∑ b, t a b := Finset.sum_comm
  have twice : 2 * (∑ a, ∑ b, if Quiet f x (B a) (B b) then 0 else μ a * μ b) ≤
      (∑ a, ∑ b, t a b) + (∑ a, ∑ b, t a b) := calc
    _ = ∑ a, ∑ b, 2 * (if Quiet f x (B a) (B b) then 0 else μ a * μ b) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ a, ∑ b, (t a b + t b a) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => point a b
    _ = (∑ a, ∑ b, t a b) + (∑ a, ∑ b, t b a) := by
      simp only [Finset.sum_add_distrib]
    _ = _ := by rw [swap]
  linarith only [twice, mean]

end QuietPortPairs
```
