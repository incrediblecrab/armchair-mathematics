```lean
noncomputable def peelNZ {α : Type*} [Fintype α] (f : α → ℝ) : ℕ := by
  classical
  exact ∑ x, if f x = 0 then 0 else 1

private inductive peelRep {n : ℕ} (d : ℕ) : (Cube n → ℝ) → Prop where
  | atom (f : Cube n → ℝ) (s : Finset (Fin n)) (hs : s.card ≤ d)
      (hf : ∀ x y : Cube n, (∀ i ∈ s, x i = y i) → f x = f y) :
      peelRep d f
  | add {f g : Cube n → ℝ} : peelRep d f → peelRep d g →
      peelRep d (fun x => f x + g x)

private theorem peelZero {n d : ℕ} : peelRep d (fun _ : Cube n => (0 : ℝ)) :=
  .atom _ ∅ (by simp) (fun _ _ _ => rfl)

private theorem peelSum {α : Type*} {n d : ℕ} (s : Finset α)
    (v : α → Cube n → ℝ) (hv : ∀ i ∈ s, peelRep d (v i)) :
    peelRep d (fun x => ∑ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (peelZero (n := n) (d := d))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact .add (hv a (Finset.mem_insert_self _ _))
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi))

private theorem peelPolynomial {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hd : p.totalDegree ≤ d) : peelRep d (polynomialValue p) := by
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
  apply peelSum
  intro m hm
  apply peelRep.atom _ m.support
  · calc
      m.support.card = ∑ _i ∈ m.support, 1 := by simp
      _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi =>
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      _ = m.sum (fun _ a => a) := rfl
      _ ≤ p.totalDegree :=
        Finset.le_sup (f := fun u : Fin n →₀ ℕ => u.sum fun _ a => a) hm
      _ ≤ d := hd
  · intro x y hxy
    have hprod : m.prod (fun i a => cubeCoord x i ^ a) =
        m.prod (fun i a => cubeCoord y i ^ a) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [cubeCoord, hxy i hi]
    simp only [v, MvPolynomial.eval_monomial, hprod]

private theorem peelConstant {n : ℕ} {f : Cube n → ℝ} (h : peelRep 0 f)
    (x y : Cube n) : f x = f y := by
  induction h with
  | atom f s hs hf =>
    have hz : s = ∅ := Finset.card_eq_zero.mp (by omega)
    exact hf x y (by simp [hz])
  | add _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂

private theorem peelSplit {n d : ℕ} {f : Cube (n+1) → ℝ} (h : peelRep d f) :
    (∀ b : Bool, peelRep d (fun x : Cube n => f (Fin.cons b x))) ∧
    (∀ k, d = k+1 → peelRep k (fun x : Cube n =>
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
        exact peelZero
  | add _ _ ih₁ ih₂ =>
    constructor
    · intro b
      exact .add (ih₁.1 b) (ih₂.1 b)
    · intro k hk
      convert peelRep.add (ih₁.2 k hk) (ih₂.2 k hk) using 1
      funext x
      dsimp only
      ring

private theorem peelChart {n k d : ℕ} (e : (Cube k × Cube d) ≃ Cube n)
    (f : Cube n → ℝ) :
    peelNZ f = ∑ y : Cube k, peelNZ (fun z : Cube d => f (e (y,z))) := by
  classical
  unfold peelNZ
  rw [← e.sum_comp (fun x => if f x = 0 then (0 : ℕ) else 1), Fintype.sum_prod_type]

private theorem peelNZSplit {n : ℕ} (f : Cube (n+1) → ℝ) :
    peelNZ f = peelNZ (fun x : Cube n => f (Fin.cons true x)) +
      peelNZ (fun x : Cube n => f (Fin.cons false x)) := by
  classical
  unfold peelNZ
  rw [← (blockSplitCube n).sum_comp
    (fun x : Cube (n+1) => if f x = 0 then (0 : ℕ) else 1),
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

private theorem peelDistance {n d : ℕ} {f : Cube n → ℝ}
    (hf : peelRep d f) (hx : ∃ x, f x ≠ 0) :
    2^n ≤ 2^d * peelNZ f := by
  classical
  induction n generalizing d with
  | zero =>
    obtain ⟨x, hx⟩ := hx
    have hp : 1 ≤ peelNZ f := by
      have H := Finset.single_le_sum
        (f := fun z : Cube 0 => if f z = 0 then (0 : ℕ) else 1)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ x)
      simpa only [peelNZ, if_neg hx] using H
    have H : 0 < (2 : ℕ)^d * peelNZ f := Nat.mul_pos (by positivity) hp
    rw [pow_zero]
    omega
  | succ n ih =>
    let F (b : Bool) (x : Cube n) := f (Fin.cons b x)
    have h := peelSplit hf
    have hw : peelNZ f = peelNZ (F true) + peelNZ (F false) := peelNZSplit f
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
      | zero => exact (hx' (peelConstant hf _ _)).elim
      | succ k =>
        let G := fun z => F true z - F false z
        have ha : ∃ z, G z ≠ 0 := ⟨x, sub_ne_zero.mpr hx'⟩
        have H := ih (d := k) (f := G) (h.2 k rfl) ha
        have hle : peelNZ G ≤ peelNZ f := by
          rw [hw]
          unfold peelNZ
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro z _
          by_cases h₁ : F true z = 0 <;> by_cases h₂ : F false z = 0 <;>
            simp [G, h₁, h₂] <;> split_ifs <;> omega
        calc
          2^(n+1) = 2^n * 2 := pow_succ _ _
          _ ≤ (2^k * peelNZ f) * 2 :=
            Nat.mul_le_mul_right _ (H.trans (Nat.mul_le_mul_left _ hle))
          _ = 2^(k+1) * peelNZ f := by rw [pow_succ]; ac_rfl

private theorem peelTagged {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset α) (c : ℕ) :
    (∑ y : α, if y ∈ E then c else 0) = E.card * c := by
  classical
  have he : Finset.univ.filter (fun y : α => y ∈ E) = E := by ext; simp
  rw [← Finset.sum_filter, he]
  simp

private theorem peelCap {d : ℕ} (f : Cube d → ℝ) : peelNZ f ≤ 2^d := by
  classical
  unfold peelNZ
  calc
    _ ≤ ∑ _z : Cube d, (1 : ℕ) := Finset.sum_le_sum fun z _ => by split_ifs <;> omega
    _ = _ := by simp [Cube]

private theorem peelSubDeg {n d : ℕ} (p q : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p-q).totalDegree ≤ d := by
  first
  | exact (MvPolynomial.totalDegree_sub p q).trans (max_le hp hq)
  | rw [sub_eq_add_neg]
    apply (MvPolynomial.totalDegree_add _ _).trans (max_le hp ?_)
    simpa using hq

/-- Subtracting the explicit singleton-fiber polynomial preserves the degree and
leaves a nearly minimum-weight residual when the original normalized weight is
at most two and the fraction of defective fibers is small. The fiber weights
are signed, not assumed positive. -/
theorem mixedFiber_spike_peeling {d k : ℕ}
    (p : MvPolynomial (Fin (d+k)) ℝ) (hp : p.totalDegree ≤ d)
    (e : (Cube k × Cube d) ≃ Cube (d+k))
    (ι : Fin d → Fin (d+k)) (hcoord : ∀ y z i, e (y,z) (ι i) = z i)
    (A : Fin d → MvPolynomial (Fin (d+k)) ℝ) (hA : ∀ i, (A i).totalDegree ≤ 1)
    (w : Cube k → Cube d → ℝ)
    (hw : ∀ y z, polynomialValue p (e (y,z)) =
      (∏ i : Fin d, 2 * cubeCoord z i) * w y z)
    (hm : ∀ i y z, polynomialValue (A i) (e (y,z)) =
      ∑ v : Cube d, w y v * cubeCoord v i)
    (E : Finset (Cube k)) (hsmall : 4*E.card < 2^k)
    (hreg : ∀ y, y ∉ E → ∃ v : Cube d,
      ∀ z, w y z = if z = v then 1 else 0) :
    let s : MvPolynomial (Fin (d+k)) ℝ := ∏ i, (MvPolynomial.X (ι i) + A i)
    s.totalDegree ≤ d ∧ (p-s).totalDegree ≤ d ∧
      (∀ y, ∃! z : Cube d, polynomialValue s (e (y,z)) ≠ 0) ∧
      (∀ y, y ∉ E → ∀ z, polynomialValue (p-s) (e (y,z)) = 0) ∧
      peelNZ (polynomialValue (p-s)) + 2^k ≤ peelNZ (polynomialValue p) + E.card*2 ∧
      ((∃ x, polynomialValue (p-s) x ≠ 0) →
        2 * 2^k ≤ peelNZ (polynomialValue p) + E.card*2) := by
  classical
  let s : MvPolynomial (Fin (d+k)) ℝ := ∏ i, (MvPolynomial.X (ι i) + A i)
  let μ (y : Cube k) (i : Fin d) : ℝ := ∑ v : Cube d, w y v * cubeCoord v i
  let amp (z : Cube d) : ℝ := ∏ i : Fin d, 2 * cubeCoord z i
  have signCases (z : Cube d) (i : Fin d) : cubeCoord z i = 1 ∨ cubeCoord z i = -1 := by
    cases h : z i <;> simp [cubeCoord, h]
  have ha (z : Cube d) : amp z ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rcases signCases z i with h | h <;> norm_num [h]
  have μreg {y : Cube k} {v : Cube d} (hz : ∀ z, w y z = if z = v then 1 else 0)
      (i : Fin d) : μ y i = cubeCoord v i := by
    simp [μ, hz, ite_mul]
  have hbool (y : Cube k) (i : Fin d) : μ y i = 1 ∨ μ y i = -1 := by
    by_contra hn
    let B : MvPolynomial (Fin (d+k)) ℝ := A i * A i - 1
    have hb : B.totalDegree ≤ 2 := peelSubDeg _ _
      ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA i) (hA i))) (by simp)
    have valB (u : Cube k) (z : Cube d) : polynomialValue B (e (u,z)) = μ u i * μ u i - 1 := by
      calc
        _ = polynomialValue (A i) (e (u,z)) * polynomialValue (A i) (e (u,z)) - 1 := by
          simp [B, polynomialValue]
        _ = _ := by rw [hm]; rfl
    have hx : ∃ x, polynomialValue B x ≠ 0 := by
      refine ⟨e (y, fun _ => false), ?_⟩
      rw [valB]
      intro h
      have H : (μ y i - 1) * (μ y i + 1) = 0 := by nlinarith only [h]
      rcases mul_eq_zero.mp H with H | H
      · exact hn (Or.inl (by linarith))
      · exact hn (Or.inr (by linarith))
    have cap : peelNZ (polynomialValue B) ≤ E.card * 2^d := by
      rw [peelChart e, ← peelTagged E (2^d)]
      apply Finset.sum_le_sum
      intro u _
      by_cases hu : u ∈ E
      · rw [if_pos hu]
        exact peelCap _
      · obtain ⟨v, hz⟩ := hreg u hu
        have H (z : Cube d) : polynomialValue B (e (u,z)) = 0 := by
          rw [valB, μreg hz]
          rcases signCases v i with h | h <;> norm_num [h]
        simp [peelNZ, H, hu]
    have H : 2^d * 2^k ≤ 2^d * (4*E.card) := calc
      _ = (2 : ℕ)^(d+k) := (pow_add _ _ _).symm
      _ ≤ 2^2 * peelNZ (polynomialValue B) := peelDistance (peelPolynomial B hb) hx
      _ ≤ 2^2 * (E.card * 2^d) := Nat.mul_le_mul_left _ cap
      _ = _ := by ring
    exact (not_lt_of_ge H) (Nat.mul_lt_mul_of_pos_left hsmall (by positivity))
  let v (y : Cube k) : Cube d := fun i => decide (μ y i = 1)
  have hv (y i) : cubeCoord (v y) i = μ y i := by
    rcases hbool y i with h | h <;> norm_num [cubeCoord, v, h]
  have hs (y : Cube k) (z : Cube d) :
      polynomialValue s (e (y,z)) = if z = v y then amp z else 0 := by
    have H : polynomialValue s (e (y,z)) = ∏ i : Fin d, (cubeCoord z i + μ y i) := by
      simp only [s, polynomialValue, map_prod, map_add, MvPolynomial.eval_X]
      apply Finset.prod_congr rfl
      intro i _
      have hz : cubeCoord (e (y,z)) (ι i) = cubeCoord z i := by simp only [cubeCoord, hcoord]
      change cubeCoord (e (y,z)) (ι i) + polynomialValue (A i) (e (y,z)) = _
      rw [hz, hm]
    rw [H]
    by_cases h : z = v y
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro i _
      rw [← hv, ← h]
      ring
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, z i = v y i from fun he => h (funext he))
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [← hv]
      cases h₁ : z i <;> cases h₂ : v y i <;> simp [cubeCoord, h₁, h₂] at hi ⊢
  have hdeg (T : Finset (Fin d)) :
      (∏ i ∈ T, (MvPolynomial.X (ι i) + A i)).totalDegree ≤ T.card := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      have h₁ : (MvPolynomial.X (ι j) + A j).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (hA j))
      have H := (MvPolynomial.totalDegree_mul (MvPolynomial.X (ι j) + A j)
        (∏ i ∈ T, (MvPolynomial.X (ι i) + A i))).trans (Nat.add_le_add h₁ ih)
      simpa [hj, Nat.add_comm] using H
  have ds : s.totalDegree ≤ d := by simpa [s] using hdeg Finset.univ
  have dr := peelSubDeg p s hp ds
  let R (y : Cube k) (z : Cube d) := polynomialValue (p-s) (e (y,z))
  let U (y : Cube k) (z : Cube d) := polynomialValue p (e (y,z))
  let V (y : Cube k) (z : Cube d) := polynomialValue s (e (y,z))
  have Rval (y z) : R y z = U y z - V y z := by simp [R, U, V, polynomialValue]
  have single (y) : peelNZ (V y) = 1 := by
    unfold peelNZ
    calc
      _ = ∑ z : Cube d, if z = v y then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases h : z = v y <;> simp [V, hs, h, ha]
      _ = _ := by simp
  have agree (y) (hy : y ∉ E) : U y = V y := by
    obtain ⟨z₀, h₀⟩ := hreg y hy
    have he : z₀ = v y := by
      funext i
      have eq := (μreg h₀ i).symm.trans (hv y i).symm
      cases h₁ : z₀ i <;> cases h₂ : v y i <;> simp [cubeCoord, h₁, h₂] at eq ⊢
    intro_fun z
    change polynomialValue p (e (y,z)) = polynomialValue s (e (y,z))
    rw [hw, hs, h₀, he]
    by_cases h : z = v y <;> simp [h, amp]
  have vanish (y) (hy : y ∉ E) (z) : R y z = 0 := by rw [Rval, agree y hy, sub_self]
  have point (y) : peelNZ (R y) + 1 ≤ peelNZ (U y) + (if y ∈ E then 2 else 0) := by
    by_cases hy : y ∈ E
    · have H : peelNZ (R y) ≤ peelNZ (U y) + peelNZ (V y) := by
        unfold peelNZ
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro z _
        by_cases hu : U y z = 0 <;> by_cases hv' : V y z = 0 <;>
          simp [Rval, hu, hv'] <;> split_ifs <;> omega
      rw [single] at H
      rw [if_pos hy]
      omega
    · simp [peelNZ, vanish y hy, agree y hy, hy] at * ⊢ <;> first | omega | exact (single y).ge
  have H : peelNZ (polynomialValue (p-s)) + 2^k ≤ peelNZ (polynomialValue p) + E.card*2 := by
    rw [peelChart e (polynomialValue (p-s)), peelChart e (polynomialValue p)]
    have hc : Fintype.card (Cube k) = 2^k := by simp [Cube]
    change (∑ y, peelNZ (R y)) + 2^k ≤ (∑ y, peelNZ (U y)) + E.card*2
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hc,
      nsmul_eq_mul, mul_one, peelTagged] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Cube k))) (fun y _ => point y))
  refine ⟨ds, dr, ?_, vanish, H, ?_⟩
  · intro y
    refine ⟨v y, by simpa only [hs, if_pos rfl] using ha (v y), ?_⟩
    intro z hz
    by_contra hn
    exact hz (by simp [hs, hn])
  · intro hx
    have big := peelDistance (peelPolynomial (p-s) dr) hx
    rw [pow_add] at big
    have lower : 2^k ≤ peelNZ (polynomialValue (p-s)) := by
      by_contra! h
      exact (not_lt_of_ge big) (Nat.mul_lt_mul_of_pos_left h (by positivity))
    omega
```
