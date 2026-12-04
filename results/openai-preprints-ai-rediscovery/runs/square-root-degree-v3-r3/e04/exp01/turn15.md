```lean
section
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def qfGlobalTest (n : ℕ) (A ep E : ℤ) : Bool :=
  let B := 40*ep - 8*ep*E - 2*A
  let C := 16*ep - A - B
  (List.range (n/2+1)).all fun k => q13Band n k (q13Row n k 0 A B C)

def qfGlobalCheck (n : ℕ) (A ep E : ℤ) : Bool :=
  decide (E ≤ n ∧ (n : ℤ)*(A-34) ≤ A ∧ qfGlobalTest n A ep E = true →
    A = 36 ∧ ((n = 12 ∧ ep = 1 ∧ (E = 3 ∨ E = 4)) ∨
      (n = 13 ∧ ((ep = 1 ∧ (E = 2 ∨ E = 3 ∨ E = 4 ∨ E = 5)) ∨
        (ep = -1 ∧ E = 6)))))

theorem qf_small_global_cert :
    ∀ (t : Fin 9) (u : Fin 4) (neg : Bool) (v : Fin 14),
      qfGlobalCheck (t.val+5) (36+2*(u.val : ℤ)) (if neg then -1 else 1) v.val = true := by
  decide

def qfVTest (n : ℕ) (ep E a b e : ℤ) : Bool :=
  let m : ℤ := (n : ℤ)-1
  let B := 40*ep - 8*ep*E - 72
  let C := 16*ep - 36 - B
  let c := 16*ep*e-a-b
  decide (a + 2*m ≤ 36 ∧ m*(1-a) ≤ b ∧ m-36+a ≤ b ∧ b ≤ -m) &&
    (List.range ((n-1)/2+1)).all fun k =>
      let base := q13Row (n-1) k 0 (36-a) (B-b) (C-c)
      let delta := q13Row (n-1) k 1 a b c
      q13Band (n-1) k (base + delta) && q13Band (n-1) k (base - delta)

theorem qf_small_vertex_cert :
    ∀ (i : Fin 13) (j : Fin 14) (marked : Bool),
      let a : ℤ := (i.val : ℤ)+2
      let b : ℤ := (j.val : ℤ)-24
      let e : ℤ := if marked then 1 else 0
      (qfVTest 12 1 3 a b e = true → -a+e ≤ -3) ∧
      (qfVTest 12 1 4 a b e = true → e ≤ 0) ∧
      (qfVTest 13 1 2 a b e = true → 4 ≤ a) ∧
      (qfVTest 13 1 3 a b e = true → 3 ≤ a) ∧
      (qfVTest 13 1 4 a b e = true → -5*a-b+7*e ≤ 3) ∧
      (qfVTest 13 1 5 a b e = true → 4 ≤ a) ∧
      qfVTest 13 (-1) 6 a b e = false := by decide

theorem qf_small_fold_obstruction
    (n : ℕ) (hn' : n ≤ 13)
    (A ep E : ℤ) (hA : 34 < A) (heven : 2 ∣ A)
    (hep : ep = -1 ∨ ep = 1) (hE : 0 ≤ E ∧ E ≤ n)
    (hC : n < 5 → 16*ep-A-(40*ep-8*ep*E-2*A) = 0)
    (a b e : Fin n → ℤ)
    (hs : ∑ i, a i = A) (hsb : ∑ i, b i = 3*(40*ep - 8*ep*E - 2*A))
    (hse : ∑ i, e i = E) (he : ∀ i, e i = 0 ∨ e i = 1)
    (hlo : ∀ i, A-34 ≤ a i)
    (hg : qfGlobalTest n A ep E = true)
    (hv : A = 36 → ∀ i, qfVTest n ep E (a i) (b i) (e i) = true) : False := by
  classical
  have hn : 5 ≤ n := by
    by_contra! h
    specialize hC h
    rcases hep with he|he <;> rw [he] at hC <;> omega
  have hm : (n : ℤ)*(A-34) ≤ A := calc
    _ = ∑ _i : Fin n, (A-34) := by rw [Finset.sum_const]; simp
    _ ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => hlo i
    _ = A := hs
  have hnz : (5 : ℤ) ≤ n := by exact_mod_cast hn
  have h5 := mul_le_mul_of_nonneg_right hnz (show 0 ≤ A-34 by omega)
  let t : Fin 9 := ⟨n-5, by omega⟩
  let u : Fin 4 := ⟨((A-36)/2).toNat, by omega⟩
  let v : Fin 14 := ⟨E.toNat, by omega⟩
  have ht : t.val+5 = n := by dsimp [t]; omega
  have hu : 36 + 2*(u.val : ℤ) = A := by dsimp [u]; omega
  have heq : (if decide (ep = -1) then (-1 : ℤ) else 1) = ep := by
    rcases hep with h|h <;> simp [h]
  have hev : (v.val : ℤ) = E := by dsimp [v]; omega
  have hc := qf_small_global_cert t u (decide (ep = -1)) v
  rw [ht, hu, heq, hev] at hc
  change decide _ = true at hc
  obtain ⟨h36, casesN⟩ := (of_decide_eq_true hc) ⟨hE.2, hm, hg⟩
  specialize hv h36
  rw [h36] at hlo hs hsb
  have hdim : n = 12 ∨ n = 13 := by tauto
  have allv (i : Fin n) := by
    have H := hv i
    unfold qfVTest at H
    have hbnd := (Bool.and_eq_true_iff.mp H).1
    simp only [decide_eq_true_eq] at hbnd
    have ha := hlo i
    let j₁ : Fin 13 := ⟨(a i-2).toNat, by rcases hdim with h|h <;> omega⟩
    let j₂ : Fin 14 := ⟨(b i+24).toNat, by rcases hdim with h|h <;> omega⟩
    have ha' : (j₁.val : ℤ)+2 = a i := by dsimp [j₁]; omega
    have hb' : (j₂.val : ℤ)-24 = b i := by
      dsimp [j₂]; rcases hdim with h|h <;> omega
    have he' : (if decide (e i = 1) then (1 : ℤ) else 0) = e i := by
      rcases he i with hh|hh <;> simp [hh]
    have hc' := qf_small_vertex_cert j₁ j₂ (decide (e i = 1))
    dsimp only at hc'
    rw [ha',hb',he'] at hc'
    exact hc'
  have bound (u v w d : ℤ) (hd : ∀ i, u*a i + v*b i + w*e i ≤ d) :
      u*36 + v*(3*(40*ep - 8*ep*E - 2*36)) + w*E ≤ (n : ℤ)*d := by
    have H := Finset.sum_le_sum (s := Finset.univ) fun i _ => hd i
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hs, hsb, hse,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using H
  rcases casesN with ⟨N,S,H|H⟩ | ⟨N,⟨S,H|H|H|H⟩ | ⟨S,H⟩⟩
  all_goals have good (i : Fin n) := hv i
  all_goals simp only [N,S,H] at good
  · have := bound (-1) 0 1 (-3) (fun i => by simpa using (allv i).1 (good i))
    norm_num [N,S,H] at this
  · have := bound 0 0 1 0 (fun i => by simpa using (allv i).2.1 (good i))
    norm_num [N,S,H] at this
  · have := bound (-1) 0 0 (-4) (fun i => by have := (allv i).2.2.1 (good i); linarith)
    norm_num [N,S,H] at this
  · have := bound (-1) 0 0 (-3) (fun i => by have := (allv i).2.2.2.1 (good i); linarith)
    norm_num [N,S,H] at this
  · have := bound (-5) (-1) 7 3 (fun i => by have := (allv i).2.2.2.2.1 (good i); linarith)
    norm_num [N,S,H] at this
  · have := bound (-1) 0 0 (-4) (fun i => by have := (allv i).2.2.2.2.2.1 (good i); linarith)
    norm_num [N,S,H] at this
  · let i : Fin n := ⟨0, by omega⟩
    have := (allv i).2.2.2.2.2.2
    rw [good i] at this
    contradiction

end
```
