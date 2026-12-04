```lean
noncomputable def mixedFiberNZ {α : Type*} [Fintype α] (f : α → ℝ) : ℕ := by
  classical
  exact ∑ x, if f x = 0 then 0 else 1

private inductive mfRep {n : ℕ} (d : ℕ) : (Cube n → ℝ) → Prop where
  | atom (f : Cube n → ℝ) (s : Finset (Fin n)) (hs : s.card ≤ d)
      (hf : ∀ x y : Cube n, (∀ i ∈ s, x i = y i) → f x = f y) :
      mfRep d f
  | add {f g : Cube n → ℝ} : mfRep d f → mfRep d g →
      mfRep d (fun x => f x + g x)

private theorem mfZero {n d : ℕ} : mfRep d (fun _ : Cube n => (0 : ℝ)) :=
  .atom _ ∅ (by simp) (fun _ _ _ => rfl)

private theorem mfSum {α : Type*} {n d : ℕ} (s : Finset α)
    (v : α → Cube n → ℝ) (hv : ∀ i ∈ s, mfRep d (v i)) :
    mfRep d (fun x => ∑ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (mfZero (n := n) (d := d))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact .add (hv a (Finset.mem_insert_self _ _))
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi))

private theorem mfPolynomial {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hd : p.totalDegree ≤ d) : mfRep d (polynomialValue p) := by
  classical
  let v (m : Fin n →₀ ℕ) (x : Cube n) :=
    MvPolynomial.eval (cubeCoord x) (MvPolynomial.monomial m (p.coeff m))
  have he : polynomialValue p = fun x => ∑ m ∈ p.support, v m x := by
    funext x
    calc
      _ = MvPolynomial.eval (cubeCoord x)
          (∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m)) :=
        congrArg (MvPolynomial.eval (cubeCoord x)) p.as_sum
      _ = _ := by simp only [v, map_sum]
  rw [he]
  apply mfSum
  intro m hm
  apply mfRep.atom _ m.support
  · calc
      m.support.card = ∑ _i ∈ m.support, 1 := by simp
      _ ≤ ∑ i ∈ m.support, m i := by
        apply Finset.sum_le_sum
        intro i hi
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      _ = m.sum (fun _ a => a) := rfl
      _ ≤ p.totalDegree := by
        first
        | exact Finset.le_sup (f := fun u : Fin n →₀ ℕ => u.sum fun _ a => a) hm
        | exact MvPolynomial.le_totalDegree hm
      _ ≤ d := hd
  · intro x y hxy
    have hprod : m.prod (fun i a => cubeCoord x i ^ a) =
        m.prod (fun i a => cubeCoord y i ^ a) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [cubeCoord, hxy i hi]
    simp only [v, MvPolynomial.eval_monomial, hprod]

private theorem mfConstant {n : ℕ} {f : Cube n → ℝ} (h : mfRep 0 f)
    (x y : Cube n) : f x = f y := by
  induction h with
  | atom f s hs hf =>
    have hz : s = ∅ := Finset.card_eq_zero.mp (by omega)
    exact hf x y (by simp [hz])
  | add _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂

private theorem mfSplit {n d : ℕ} {f : Cube (n+1) → ℝ} (h : mfRep d f) :
    (∀ b : Bool, mfRep d (fun x : Cube n => f (Fin.cons b x))) ∧
    (∀ k, d = k+1 → mfRep k (fun x : Cube n =>
      f (Fin.cons true x) - f (Fin.cons false x))) := by
  classical
  induction h with
  | atom f s hs hf =>
    let t := Finset.univ.filter (fun j : Fin n => j.succ ∈ s)
    have hsub : t.image Fin.succ ⊆ s := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      simpa [t] using hi
    have hcard : (t.image Fin.succ).card = t.card :=
      Finset.card_image_of_injective _ (fun _ _ h => Fin.succ_inj.mp h)
    have hdep (b : Bool) (x y : Cube n) (he : ∀ i ∈ t, x i = y i) :
        f (Fin.cons b x) = f (Fin.cons b y) := by
      apply hf
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp
      · intro hi
        simpa using he i (by simpa [t] using hi)
    constructor
    · intro b
      exact .atom _ t ((hcard ▸ Finset.card_le_card hsub).trans hs) (hdep b)
    · intro k hk
      by_cases hz : 0 ∈ s
      · have hi : insert 0 (t.image Fin.succ) ⊆ s := by
          intro j hj
          rcases Finset.mem_insert.mp hj with h | h
          · simpa only [h] using hz
          · exact hsub h
        have hnot : 0 ∉ t.image Fin.succ := by
          intro h
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
          exact Fin.succ_ne_zero j hj
        have hc := Finset.card_le_card hi
        have he : (insert 0 (t.image Fin.succ)).card = t.card+1 := by
          simp [hnot, hcard]
        rw [he] at hc
        exact .atom _ t (by omega) (fun x y hxy =>
          congrArg₂ (· - ·) (hdep true x y hxy) (hdep false x y hxy))
      · have he (x : Cube n) : f (Fin.cons true x) = f (Fin.cons false x) := by
          apply hf
          intro j
          refine Fin.cases ?_ (fun i => ?_) j
          · exact fun hj => (hz hj).elim
          · simp
        simp only [he, sub_self]
        exact mfZero
  | add _ _ ih₁ ih₂ =>
    constructor
    · intro b
      exact .add (ih₁.1 b) (ih₂.1 b)
    · intro k hk
      convert mfRep.add (ih₁.2 k hk) (ih₂.2 k hk) using 1
      funext x
      dsimp only
      ring

private theorem mfNZSplit {n : ℕ} (f : Cube (n+1) → ℝ) :
    mixedFiberNZ f =
      mixedFiberNZ (fun x : Cube n => f (Fin.cons true x)) +
      mixedFiberNZ (fun x : Cube n => f (Fin.cons false x)) := by
  classical
  unfold mixedFiberNZ
  rw [← (blockSplitCube n).sum_comp
    (fun x : Cube (n+1) => if f x = 0 then (0 : ℕ) else 1),
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

private theorem mfDistance {n d : ℕ} {f : Cube n → ℝ}
    (hf : mfRep d f) (hx : ∃ x, f x ≠ 0) :
    2^n ≤ 2^d * mixedFiberNZ f := by
  classical
  induction n generalizing d with
  | zero =>
    obtain ⟨x, hx⟩ := hx
    have hp : 1 ≤ mixedFiberNZ f := by
      have H := Finset.single_le_sum
        (f := fun z : Cube 0 => if f z = 0 then (0 : ℕ) else 1)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ x)
      simpa only [mixedFiberNZ, if_neg hx] using H
    have H : 0 < (2 : ℕ)^d * mixedFiberNZ f :=
      Nat.mul_pos (by positivity) hp
    rw [pow_zero]
    omega
  | succ n ih =>
    let F (b : Bool) (x : Cube n) := f (Fin.cons b x)
    have h := mfSplit hf
    have hw : mixedFiberNZ f = mixedFiberNZ (F true) + mixedFiberNZ (F false) :=
      mfNZSplit f
    by_cases he : F true = F false
    · have ha : ∃ x, F true x ≠ 0 := by
        obtain ⟨x, hx⟩ := hx
        obtain ⟨⟨b, y⟩, rfl⟩ := (blockSplitCube n).surjective x
        change F b y ≠ 0 at hx
        cases b with
        | false => exact ⟨y, by simpa only [he] using hx⟩
        | true => exact ⟨y, hx⟩
      have H := ih (d := d) (f := F true) (h.1 true) ha
      rw [← he] at hw
      rw [pow_succ, hw, Nat.mul_add]
      omega
    · have hne : ¬ ∀ x, F true x = F false x := fun hall => he (funext hall)
      obtain ⟨x, hx'⟩ := not_forall.mp hne
      cases d with
      | zero => exact (hx' (mfConstant hf _ _)).elim
      | succ k =>
        let G := fun z => F true z - F false z
        have ha : ∃ z, G z ≠ 0 := ⟨x, sub_ne_zero.mpr hx'⟩
        have H := ih (d := k) (f := G) (h.2 k rfl) ha
        have hle : mixedFiberNZ G ≤ mixedFiberNZ f := by
          rw [hw]
          unfold mixedFiberNZ
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro z _
          by_cases h₁ : F true z = 0 <;> by_cases h₂ : F false z = 0 <;>
            simp [G, h₁, h₂] <;> split_ifs <;> omega
        calc
          2^(n+1) = 2^n * 2 := pow_succ _ _
          _ ≤ (2^k * mixedFiberNZ f) * 2 :=
            Nat.mul_le_mul_right _ (H.trans (Nat.mul_le_mul_left _ hle))
          _ = 2^(k+1) * mixedFiberNZ f := by rw [pow_succ]; ac_rfl

theorem mixedFiber_guard_obstruction {d k r excess : ℕ}
    (p L : MvPolynomial (Fin (d+k)) ℝ)
    (hp : p.totalDegree ≤ d) (hL : L.totalDegree ≤ r)
    (e : (Cube k × Cube d) ≃ Cube (d+k))
    (N : Cube k → ℕ)
    (hN : ∀ y, N y = mixedFiberNZ (fun z : Cube d => polynomialValue p (e (y,z))))
    (hpos : ∀ y, 0 < N y) (hsize : ∑ y, N y ≤ 2 * 2^k + excess)
    (E : Finset (Cube k)) (hsingle : ∀ y, N y = 1 → y ∈ E)
    (hguard : ∀ y, y ∉ E → N y = 2 → ∀ z : Cube d,
      polynomialValue p (e (y,z)) ≠ 0 → polynomialValue L (e (y,z)) = 0)
    (hwitness : ∃ x, polynomialValue p x ≠ 0 ∧ polynomialValue L x ≠ 0) :
    2^k ≤ 2^r * (3*excess + 4*E.card) := by
  classical
  let W (y : Cube k) := mixedFiberNZ (fun z : Cube d => polynomialValue (p*L) (e (y,z)))
  have hmul (x) : polynomialValue (p*L) x = polynomialValue p x * polynomialValue L x := by
    simp [polynomialValue]
  have hle (y) : W y ≤ N y := by
    rw [hN]
    unfold W mixedFiberNZ
    apply Finset.sum_le_sum
    intro z _
    change (if polynomialValue (p*L) (e (y,z)) = 0 then (0 : ℕ) else 1) ≤
      (if polynomialValue p (e (y,z)) = 0 then 0 else 1)
    rw [hmul]
    by_cases hz : polynomialValue p (e (y,z)) = 0 <;>
      simp [hz] <;> split_ifs <;> omega
  have hzero (y) (hy : y ∉ E) (hn : N y = 2) : W y = 0 := by
    unfold W mixedFiberNZ
    apply Finset.sum_eq_zero
    intro z _
    change (if polynomialValue (p*L) (e (y,z)) = 0 then (0 : ℕ) else 1) = 0
    rw [hmul]
    by_cases hz : polynomialValue p (e (y,z)) = 0
    · simp [hz]
    · simp [hguard y hy hn z hz]
  have hpoint (y) : W y + 6 ≤ 3*N y + (if y ∈ E then 4 else 0) := by
    have ha := hle y
    have hb := hpos y
    by_cases hy : y ∈ E
    · rw [if_pos hy]
      omega
    · rw [if_neg hy]
      have h₁ : N y ≠ 1 := fun h => hy (hsingle y h)
      by_cases h₂ : N y = 2
      · rw [hzero y hy h₂, h₂]
      · omega
  have hc : Fintype.card (Cube k) = 2^k := by simp [Cube]
  have hE : (∑ y : Cube k, if y ∈ E then (4 : ℕ) else 0) = 4*E.card := by
    have hfilter : Finset.univ.filter (fun y : Cube k => y ∈ E) = E := by
      ext y
      simp
    rw [← Finset.sum_filter, hfilter]
    simp [Nat.mul_comm]
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Cube k))) (fun y _ => hpoint y)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, hc, hE, nsmul_eq_mul] at H
  have hW : (∑ y, W y) ≤ 3*excess + 4*E.card := by
    have H' : (∑ y, W y) + 2^k * 6 ≤ (3*excess + 4*E.card) + 2^k * 6 := calc
      _ ≤ 3 * (∑ y, N y) + 4*E.card := H
      _ ≤ 3 * (2 * 2^k + excess) + 4*E.card :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 3 hsize) _
      _ = _ := by ring
    exact Nat.le_of_add_le_add_right H'
  have hmass : mixedFiberNZ (polynomialValue (p*L)) = ∑ y, W y := by
    unfold W mixedFiberNZ
    rw [← e.sum_comp (fun x => if polynomialValue (p*L) x = 0 then (0 : ℕ) else 1),
      Fintype.sum_prod_type]
  have hdeg : (p*L).totalDegree ≤ d+r := by
    apply le_trans _ (Nat.add_le_add hp hL)
    first
    | exact MvPolynomial.totalDegree_mul _ _
    | exact MvPolynomial.totalDegree_mul_le _ _
  obtain ⟨x, hx, hx'⟩ := hwitness
  have big := mfDistance (mfPolynomial (p*L) hdeg)
    ⟨x, by rw [hmul]; exact mul_ne_zero hx hx'⟩
  simp only [pow_add, hmass, Nat.mul_assoc] at big
  have lo : 2^k ≤ 2^r * (∑ y, W y) := by
    by_contra! hh
    exact (not_lt_of_ge big) (Nat.mul_lt_mul_of_pos_left hh (by positivity))
  exact lo.trans (Nat.mul_le_mul_left _ hW)
```
