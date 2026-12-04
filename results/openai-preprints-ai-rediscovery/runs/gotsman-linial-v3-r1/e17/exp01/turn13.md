```lean
-- A sum of functions depending on at most D bits. This representation
-- handles ordinary (not necessarily multilinear) products such as p * paRow.
inductive pjClass (n D : ℕ) : (Cube n → ℝ) → Prop where
  | atom (S : Finset (Fin n)) (hS : S.card ≤ D) (f : Cube n → ℝ)
      (hf : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) : pjClass n D f
  | add {f g : Cube n → ℝ} (hf : pjClass n D f) (hg : pjClass n D g) :
      pjClass n D (fun x => f x + g x)

private theorem pjConst (n D : ℕ) (c : ℝ) : pjClass n D (fun _ => c) :=
  .atom ∅ (by simp) _ (by intros; rfl)

private theorem pjConstZero {n : ℕ} {f : Cube n → ℝ} (h : pjClass n 0 f) :
    ∀ x y, f x = f y := by
  induction h with
  | atom S hS f hf =>
    have he : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    intro x y
    apply hf
    simp [he]
  | add _ _ ih₁ ih₂ =>
    intro x y
    exact congrArg₂ (· + ·) (ih₁ x y) (ih₂ x y)

private def pjTailSet {n : ℕ} (S : Finset (Fin (n+1))) : Finset (Fin n) :=
  Finset.univ.filter fun j => j.succ ∈ S

private theorem pjTailCard {n : ℕ} (S : Finset (Fin (n+1))) :
    (pjTailSet S).card ≤ S.card ∧
      (0 ∈ S → (pjTailSet S).card + 1 ≤ S.card) := by
  classical
  let e : Fin n ↪ Fin (n+1) := ⟨Fin.succ, Fin.succ_injective n⟩
  let U := (pjTailSet S).map e
  have hc : U.card = (pjTailSet S).card := Finset.card_map _
  have sub : U ⊆ S := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
    exact (Finset.mem_filter.mp hj).2
  have hz : (0 : Fin (n+1)) ∉ U := by
    intro hv
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hv
    exact Fin.succ_ne_zero j hj
  constructor
  · rw [← hc]
    exact Finset.card_le_card sub
  · intro h₀
    have hu : insert 0 U ⊆ S := Finset.insert_subset h₀ sub
    simpa [hz, hc] using Finset.card_le_card hu

private theorem pjGlue {n : ℕ} (S : Finset (Fin (n+1))) (x y : Cube n)
    (h : ∀ i ∈ pjTailSet S, x i = y i) (b c : Bool) (hb : 0 ∈ S → b = c) :
    ∀ i ∈ S, Fin.cons b x i = Fin.cons c y i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hb
  · intro hj
    simpa using h j (by simp [pjTailSet, hj])

theorem pjRestrict {n D : ℕ} {f : Cube (n+1) → ℝ} (h : pjClass (n+1) D f)
    (b : Bool) : pjClass n D (fun x => f (Fin.cons b x)) := by
  induction h with
  | atom S hS f hf =>
    exact .atom (pjTailSet S) ((pjTailCard S).1.trans hS) _
      (fun x y he => hf _ _ (pjGlue S x y he b b (fun _ => rfl)))
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂

theorem pjDifference {n D : ℕ} {f : Cube (n+1) → ℝ} (h : pjClass (n+1) (D+1) f) :
    pjClass n D (fun x => f (Fin.cons true x) - f (Fin.cons false x)) := by
  induction h with
  | atom S hS f hf =>
    by_cases hz : 0 ∈ S
    · have hcard := (pjTailCard S).2 hz
      exact .atom (pjTailSet S) (by omega) _
        (fun x y he => congrArg₂ (· - ·)
          (hf _ _ (pjGlue S x y he true true (fun _ => rfl)))
          (hf _ _ (pjGlue S x y he false false (fun _ => rfl))))
    · have he (x : Cube n) : f (Fin.cons true x) = f (Fin.cons false x) :=
        hf _ _ (pjGlue S x x (fun _ _ => rfl) true false (fun h₀ => (hz h₀).elim))
      simpa only [he, sub_self] using (pjConst n D 0)
  | @add f g _ _ ih₁ ih₂ =>
    convert pjClass.add ih₁ ih₂ using 1
    funext x
    ring

noncomputable def pjCount {n : ℕ} (f : Cube n → ℝ) : ℝ :=
  ∑ x, if f x = 0 then 0 else (1 : ℝ)

private theorem pjCountStep {n : ℕ} (f : Cube (n+1) → ℝ) :
    pjCount f = pjCount (fun x => f (Fin.cons true x)) +
      pjCount (fun x => f (Fin.cons false x)) := by
  unfold pjCount
  rw [← (blockSplitCube n).sum_comp (fun x => if f x = 0 then 0 else (1 : ℝ)),
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

private theorem pjCountDiff {n : ℕ} (f g : Cube n → ℝ) :
    pjCount (fun x => f x - g x) ≤ pjCount f + pjCount g := by
  unfold pjCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hf : f x = 0 <;> by_cases hg : g x = 0 <;>
    by_cases h : f x - g x = 0 <;> simp_all

theorem pjFloor (n D : ℕ) (f : Cube n → ℝ) (hf : pjClass n D f)
    (hnz : ∃ x, f x ≠ 0) : (2 : ℝ)^n ≤ (2 : ℝ)^D * pjCount f := by
  induction n generalizing D with
  | zero =>
    obtain ⟨x,hx⟩ := hnz
    have hc : 1 ≤ pjCount f := by
      calc
        1 = (if f x = 0 then 0 else (1 : ℝ)) := by simp [hx]
        _ ≤ _ := Finset.single_le_sum (s := Finset.univ)
          (fun (i : Cube 0) _ => show 0 ≤ (if f i = 0 then 0 else (1 : ℝ)) by
            split <;> norm_num) (Finset.mem_univ x)
    simpa using mul_le_mul (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := D))
      hc (by norm_num) (by positivity)
  | succ n ih =>
    let F (b : Bool) (x : Cube n) := f (Fin.cons b x)
    have hsplit : pjCount f = pjCount (F true) + pjCount (F false) := pjCountStep f
    by_cases he : F true = F false
    · have hn : ∃ x, F false x ≠ 0 := by
        obtain ⟨z,hz⟩ := hnz
        obtain ⟨⟨b,x⟩,rfl⟩ := (blockSplitCube n).surjective z
        change F b x ≠ 0 at hz
        cases b
        · exact ⟨x,hz⟩
        · exact ⟨x, by simpa only [he] using hz⟩
      have hh := ih D (F false) (pjRestrict hf false) hn
      rw [hsplit, he, pow_succ]
      linarith only [hh]
    · have hdiff : ∃ x, F true x - F false x ≠ 0 := by
        by_contra! h
        exact he (funext fun x => sub_eq_zero.mp (h x))
      cases D with
      | zero =>
        exact (he (funext fun x => pjConstZero hf _ _)).elim
      | succ D =>
        have hh := ih D _ (pjDifference hf) hdiff
        have hle := mul_le_mul_of_nonneg_left (pjCountDiff (F true) (F false))
          (show 0 ≤ (2 : ℝ)^D by positivity)
        rw [hsplit, pow_succ, pow_succ (2 : ℝ) D]
        linarith only [hh, hle]

#check MvPolynomial.as_sum
#check MvPolynomial.eval_monomial
#check MvPolynomial.le_totalDegree
#check Finsupp.card_support_le_sum
#check Finsupp.prod_congr
```
