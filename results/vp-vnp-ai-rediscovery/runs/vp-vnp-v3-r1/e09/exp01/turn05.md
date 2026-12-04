```lean
theorem lbProdExpand {I F : Type} [DecidableEq I] [CommRing F]
    (s : Finset I) (a c b : I → F) :
    (∏ i ∈ s, (a i * c i + b i)) =
      ∑ t ∈ s.powerset, (∏ i ∈ t, a i) *
        ((∏ i ∈ t, c i) * ∏ i ∈ s \ t, b i) := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_mul_distrib, mul_assoc]

theorem lbSepCard {P J F : Type} [Fintype P] [Fintype J] [Field F]
    (a : P → J → F) (b : J → P → F)
    (hoff : ∀ p q : P, p ≠ q → (∑ j, a p j * b j q) = 0)
    (hon : ∀ p : P, (∑ j, a p j * b j p) ≠ 0) :
    Fintype.card P ≤ Fintype.card J := by
  classical
  let L : Matrix P J F := Matrix.of a
  let R : Matrix J P F := Matrix.of fun j q => b j q / (∑ i, a q i * b i q)
  have he : L * R = 1 := by
    ext p q
    change (∑ j, a p j * (b j q / _)) = _
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    by_cases h : p = q
    · subst q
      simp [hon]
    · simp [hoff p q h, h]
  calc
    Fintype.card P = (1 : Matrix P P F).rank := by simp
    _ = (L * R).rank := by rw [he]
    _ ≤ L.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card J := Matrix.rank_le_card_width _

section LowerBound
variable {I L F : Type} [Fintype I] [Fintype L] [Field F]

def lbMat (u : I → F) (c : I → (I ⊕ L) → F)
    (b : Matrix (I ⊕ L) (I ⊕ L) F) : Matrix (I ⊕ L) (I ⊕ L) F :=
  Matrix.of fun j => Sum.elim (fun i => u i * c i j + b j (.inl i))
    (fun l => b j (.inr l))

noncomputable def lbCoef [DecidableEq I] [DecidableEq L] (c : I → (I ⊕ L) → F)
    (b : Matrix (I ⊕ L) (I ⊕ L) F) (t : Finset I) (σ : Equiv.Perm (I ⊕ L)) : F :=
  ((↑(Equiv.Perm.sign σ) : ℤ) : F) *
    (((∏ i ∈ t, c i (σ (.inl i))) *
      ∏ i ∈ Finset.univ \ t, b (σ (.inl i)) (.inl i)) *
      ∏ l : L, b (σ (.inr l)) (.inr l))

theorem lbDetExpand [DecidableEq I] [DecidableEq L] (u : I → F)
    (c : I → (I ⊕ L) → F) (b : Matrix (I ⊕ L) (I ⊕ L) F) :
    (lbMat u c b).det =
      ∑ t : Finset I, (∏ i ∈ t, u i) * ∑ σ, lbCoef c b t σ := by
  classical
  calc
    _ = ∑ σ : Equiv.Perm (I ⊕ L), ∑ t : Finset I,
          (∏ i ∈ t, u i) * lbCoef c b t σ := by
      rw [Matrix.det_apply']
      apply Finset.sum_congr rfl
      intro σ _
      rw [Fintype.prod_sum_type]
      simp only [lbMat, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
      rw [lbProdExpand Finset.univ]
      simp only [Finset.powerset_univ, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      unfold lbCoef
      ring
    _ = ∑ t : Finset I, ∑ σ : Equiv.Perm (I ⊕ L),
          (∏ i ∈ t, u i) * lbCoef c b t σ := Finset.sum_comm
    _ = _ := by simp_rw [Finset.mul_sum]

theorem lbGraphCard {Q : Type} [Fintype Q] (u : Q → I → F)
    (c : I → (I ⊕ L) → F) (b : Q → Matrix (I ⊕ L) (I ⊕ L) F)
    (hoff : ∀ p q, p ≠ q → ∃ v : (I ⊕ L) → F, v ≠ 0 ∧
      (lbMat (u p) c (b q)).transpose.mulVec v = 0)
    (hon : ∀ p (v : (I ⊕ L) → F),
      (lbMat (u p) c (b p)).transpose.mulVec v = 0 → v = 0) :
    Fintype.card Q ≤ 2 ^ Fintype.card I := by
  classical
  rw [← Fintype.card_finset]
  apply lbSepCard (fun p t => ∏ i ∈ t, u p i) (fun t q => ∑ σ, lbCoef c (b q) t σ)
  · intro p q hpq
    rw [← lbDetExpand, ← Matrix.det_transpose]
    exact Matrix.exists_mulVec_eq_zero_iff.mp (hoff p q hpq)
  · intro p
    rw [← lbDetExpand, ← Matrix.det_transpose]
    intro hz
    obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    exact hv (hon p v he)

structure lbAff (J K : Type) where
  const : K
  lin : J → K

def lbAff.dir {J : Type} [Fintype J] (a : lbAff J F) (v : J → F) : F :=
  ∑ j, a.lin j * v j

def lbAff.val {J : Type} [Fintype J] (a : lbAff J F) (v : J → F) : F :=
  a.const + a.dir v

theorem lbAff.dir_sub {J : Type} [Fintype J] (a : lbAff J F) (p q : J → F) :
    a.dir (fun j => p j - q j) = a.val p - a.val q := by
  simp only [lbAff.dir, lbAff.val, mul_sub, Finset.sum_sub_distrib]
  ring

variable (a b d : I → lbAff (I ⊕ L) F) (h : L → lbAff (I ⊕ L) F)

def lbRest (q : (I ⊕ L) → F) : Matrix (I ⊕ L) (I ⊕ L) F :=
  Matrix.of fun j => Sum.elim (fun i => (b i).val q * (a i).lin j - (d i).lin j)
    (fun l => (h l).lin j)

def lbJac (p q : (I ⊕ L) → F) : Matrix (I ⊕ L) (I ⊕ L) F :=
  (lbMat (fun i => (a i).val p) (fun i => (b i).lin) (lbRest a b d h q)).transpose

theorem lbJac_prod (p q v : (I ⊕ L) → F) (i : I) :
    (lbJac a b d h p q).mulVec v (.inl i) =
      (a i).val p * (b i).dir v + ((b i).val q * (a i).dir v - (d i).dir v) := by
  change (∑ j, ((a i).val p * (b i).lin j + ((b i).val q * (a i).lin j -
    (d i).lin j)) * v j) = _
  simp only [lbAff.dir, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem lbJac_lin (p q v : (I ⊕ L) → F) (l : L) :
    (lbJac a b d h p q).mulVec v (.inr l) = (h l).dir v := rfl

-- With m affine-product equations and any number of affine equations,
-- a square system has at most 2^m distinct nonsingular solutions.
theorem lbSimpleFiberBound {Q : Type} [Fintype Q] (w : Q → (I ⊕ L) → F)
    (hw : Function.Injective w)
    (hprod : ∀ p i, (d i).val (w p) = (a i).val (w p) * (b i).val (w p))
    (hlin : ∀ p l, (h l).val (w p) = 0)
    (hsimple : ∀ p v, (∀ i, (a i).val (w p) * (b i).dir v +
        ((b i).val (w p) * (a i).dir v - (d i).dir v) = 0) →
      (∀ l, (h l).dir v = 0) → v = 0) :
    Fintype.card Q ≤ 2 ^ Fintype.card I := by
  classical
  apply lbGraphCard (fun p i => (a i).val (w p)) (fun i => (b i).lin)
    (fun q => lbRest a b d h (w q))
  · intro p q hpq
    refine ⟨fun j => w p j - w q j, ?_, ?_⟩
    · intro he
      exact hpq (hw (funext fun j => sub_eq_zero.mp (congrFun he j)))
    · change (lbJac a b d h (w p) (w q)).mulVec (fun j => w p j - w q j) = 0
      funext j
      cases j with
      | inl i =>
        simp only [lbJac_prod, lbAff.dir_sub, hprod, Pi.zero_apply]
        ring
      | inr l =>
        simp [lbJac_lin, lbAff.dir_sub, hlin]
  · intro p v hv
    change (lbJac a b d h (w p) (w p)).mulVec v = 0 at hv
    apply hsimple p v
    · intro i
      simpa only [lbJac_prod, Pi.zero_apply] using congrFun hv (.inl i)
    · intro l
      simpa only [lbJac_lin, Pi.zero_apply] using congrFun hv (.inr l)

end LowerBound
```
