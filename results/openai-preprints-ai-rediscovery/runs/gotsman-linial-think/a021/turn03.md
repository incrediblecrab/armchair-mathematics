```lean
/- A finite palette of linear combinations for testing vector-valued scores.
On an edge whose endpoint vectors have nonpositive inner product, a constant
fraction of the palette cuts the edge, independently of the feature dimension.
The zero coefficient is important: ordinary random signs do not have the
Gaussian mixed fourth moment used below. -/

def gramSeed (j : Fin 6) : ℝ :=
  if j = 0 then 1 else if j = 1 then -1 else 0

noncomputable def gramProbe {m : ℕ} (u : Fin m → ℝ) (s : Fin m → Fin 6) : ℝ :=
  ∑ i, u i * gramSeed (s i)

noncomputable def gramMean {m : ℕ} (F : (Fin m → Fin 6) → ℝ) : ℝ :=
  (∑ s, F s) / (6 : ℝ)^m

noncomputable def gramVar {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  (∑ i, (u i)^2) / 3

private noncomputable def gramMoment {m : ℕ} (u : Fin m → ℝ) (k : ℕ) (t : ℝ) :=
  gramMean fun s => (t + gramProbe u s)^k

private def gramSplit (m : ℕ) : (Fin 6 × (Fin m → Fin 6)) ≃ (Fin (m+1) → Fin 6) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv := by rintro ⟨s,x⟩; simp
  right_inv := by
    intro x
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem gramStep {m : ℕ} (u : Fin (m+1) → ℝ) (k : ℕ) (t : ℝ) :
    gramMoment u k t =
      (gramMoment (fun i : Fin m => u i.succ) k (t+u 0) +
       gramMoment (fun i : Fin m => u i.succ) k (t-u 0) +
       4 * gramMoment (fun i : Fin m => u i.succ) k t) / 6 := by
  classical
  let v := fun i : Fin m => u i.succ
  let F (a : ℝ) := ∑ s : Fin m → Fin 6, (a + gramProbe v s)^k
  have shift (b : Fin 6) (s : Fin m → Fin 6) :
      t + gramProbe u (Fin.cons b s) = (t + u 0 * gramSeed b) + gramProbe v s := by
    simp [gramProbe, Fin.sum_univ_succ, v, add_assoc]
  have split : (∑ s : Fin (m+1) → Fin 6, (t + gramProbe u s)^k) =
      ∑ b : Fin 6, F (t + u 0 * gramSeed b) := by
    rw [← (gramSplit m).sum_comp (fun s => (t + gramProbe u s)^k),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg (fun a : ℝ => a^k) (shift b s)
  have six : (∑ b : Fin 6, F (t + u 0 * gramSeed b)) =
      F (t+u 0) + F (t-u 0) + 4 * F t := by
    norm_num [Fin.sum_univ_succ, gramSeed, sub_eq_add_neg] <;> ring
  change (∑ s : Fin (m+1) → Fin 6, (t + gramProbe u s)^k) / (6:ℝ)^(m+1) =
    (F (t+u 0)/(6:ℝ)^m + F (t-u 0)/(6:ℝ)^m + 4*(F t/(6:ℝ)^m))/6
  rw [split, six, pow_succ]
  field_simp <;> ring

private noncomputable def gramG8 (t b : ℝ) :=
  t^8 + 28*b*t^6 + 210*b^2*t^4 + 420*b^3*t^2 + 105*b^4

private theorem gramMoments {m : ℕ} (u : Fin m → ℝ) :
    (∀ t, gramMoment u 2 t = t^2 + gramVar u) ∧
    (∀ t, gramMoment u 4 t = t^4 + 6*gramVar u*t^2 + 3*(gramVar u)^2) ∧
    (∀ t, gramMoment u 8 t ≤ gramG8 t (gramVar u)) := by
  induction m with
  | zero => simp [gramMoment, gramMean, gramVar, gramProbe, gramG8]
  | succ m ih =>
    let v := fun i : Fin m => u i.succ
    obtain ⟨h2,h4,h8⟩ := ih v
    have hs : gramVar u = gramVar v + (u 0)^2/3 := by
      simp only [gramVar, Fin.sum_univ_succ, v]
      ring
    have step (k : ℕ) (t : ℝ) : gramMoment u k t =
        (gramMoment v k (t+u 0) + gramMoment v k (t-u 0) + 4*gramMoment v k t)/6 :=
      gramStep u k t
    refine ⟨?_, ?_, ?_⟩
    · intro t
      simp only [step, hs, h2]
      ring
    · intro t
      simp only [step, hs, h4]
      ring
    · intro t
      rw [step, hs]
      calc
        _ ≤ (gramG8 (t+u 0) (gramVar v) + gramG8 (t-u 0) (gramVar v) +
              4*gramG8 t (gramVar v))/6 := by
          linarith only [h8 (t+u 0), h8 (t-u 0), h8 t]
        _ ≤ _ := by
          have hv : 0 ≤ gramVar v := by
            unfold gramVar
            positivity
          apply sub_nonneg.mp
          unfold gramG8
          ring_nf
          positivity

private theorem gramAdd {m : ℕ} (f g : (Fin m → Fin 6) → ℝ) :
    gramMean (fun s => f s + g s) = gramMean f + gramMean g := by
  simp only [gramMean, Finset.sum_add_distrib, add_div]

private theorem gramSub {m : ℕ} (f g : (Fin m → Fin 6) → ℝ) :
    gramMean (fun s => f s - g s) = gramMean f - gramMean g := by
  simp only [gramMean, Finset.sum_sub_distrib, sub_div]

private theorem gramScale {m : ℕ} (b : ℝ) (f : (Fin m → Fin 6) → ℝ) :
    gramMean (fun s => b * f s) = b * gramMean f := by
  simp only [gramMean, ← Finset.mul_sum]
  ring

private theorem gramMono {m : ℕ} {f g : (Fin m → Fin 6) → ℝ} (h : ∀ s, f s ≤ g s) :
    gramMean f ≤ gramMean g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => h s) (by positivity)

private theorem gramMinorant (a b : ℝ) :
    192*(a*b)^2 - (a*b)^4 - 1024*(a*b) ≤
      20480 * (if thresholdSign a ≠ thresholdSign b then (1:ℝ) else 0) := by
  let y := a*b
  change 192*y^2 - y^4 - 1024*y ≤ _
  by_cases h : thresholdSign a ≠ thresholdSign b
  · rw [if_pos h, mul_one]
    nlinarith only [sq_nonneg (y+8), sq_nonneg (y^2-128)]
  · rw [if_neg h, mul_zero]
    have hy : 0 ≤ y := by
      by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
      · exact mul_nonneg ha hb
      · norm_num [thresholdSign, ha, hb] at h
      · norm_num [thresholdSign, ha, hb] at h
      · exact mul_nonneg_of_nonpos_of_nonpos (not_le.mp ha).le (not_le.mp hb).le
    have hc := mul_nonneg (mul_nonneg hy (sq_nonneg (y-8)))
      (show 0 ≤ y+16 by linarith)
    nlinarith only [hc]

theorem gramObtuseCut {m : ℕ} (u v : Fin m → ℝ)
    (hu : gramVar u = 1) (hv : gramVar v = 1) (hd : ∑ i, u i * v i ≤ 0) :
    87 ≤ 20480 * gramMean (fun s =>
      if thresholdSign (gramProbe u s) ≠ thresholdSign (gramProbe v s) then 1 else 0) := by
  classical
  let A := gramProbe u
  let B := gramProbe v
  let c := (∑ i, u i * v i)/3
  have hc : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hd (by norm_num)
  let p := fun i => u i + v i
  let q := fun i => u i - v i
  have vp : gramVar p = 2+2*c := by
    have e (i) : (u i+v i)^2 = (u i)^2+(v i)^2+2*(u i*v i) := by ring
    unfold gramVar at hu hv
    simp only [gramVar, p, e, Finset.sum_add_distrib, ← Finset.mul_sum, c]
    linarith only [hu,hv]
  have vq : gramVar q = 2-2*c := by
    have e (i) : (u i-v i)^2 = (u i)^2+(v i)^2-2*(u i*v i) := by ring
    unfold gramVar at hu hv
    simp only [gramVar, q, e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, c]
    linarith only [hu,hv]
  have plus (s) : gramProbe p s = A s + B s := by
    simp only [gramProbe, A, B, p, add_mul, Finset.sum_add_distrib]
  have minus (s) : gramProbe q s = A s - B s := by
    simp only [gramProbe, A, B, q, sub_mul, Finset.sum_sub_distrib]
  have normMom (f : Fin m → ℝ) (hf : gramVar f = 1) :
      gramMean (fun s => (gramProbe f s)^2) = 1 ∧
      gramMean (fun s => (gramProbe f s)^4) = 3 ∧
      gramMean (fun s => (gramProbe f s)^8) ≤ 105 := by
    obtain ⟨h2,h4,h8⟩ := gramMoments f
    exact ⟨by simpa [gramMoment,hf] using h2 0,
      by simpa [gramMoment,hf] using h4 0,
      by simpa [gramMoment,gramG8,hf] using h8 0⟩
  obtain ⟨a2,a4,a8⟩ := normMom u hu
  obtain ⟨b2,b4,b8⟩ := normMom v hv
  change gramMean (fun s => (A s)^2) = 1 at a2
  change gramMean (fun s => (B s)^2) = 1 at b2
  change gramMean (fun s => (A s)^4) = 3 at a4
  change gramMean (fun s => (B s)^4) = 3 at b4
  change gramMean (fun s => (A s)^8) ≤ 105 at a8
  change gramMean (fun s => (B s)^8) ≤ 105 at b8
  have p2 : gramMean (fun s => (A s+B s)^2) = 2+2*c := by
    simpa [gramMoment, plus, vp] using (gramMoments p).1 0
  have p4 : gramMean (fun s => (A s+B s)^4) = 3*(2+2*c)^2 := by
    simpa [gramMoment, plus, vp] using (gramMoments p).2.1 0
  have q4 : gramMean (fun s => (A s-B s)^4) = 3*(2-2*c)^2 := by
    simpa [gramMoment, minus, vq] using (gramMoments q).2.1 0
  have ab : gramMean (fun s => A s * B s) ≤ 0 := by
    have e (s) : (A s+B s)^2 = (A s)^2 + (B s)^2 + 2*(A s*B s) := by ring
    simp only [e, gramAdd, gramScale, a2, b2] at p2
    linarith only [hc,p2]
  have ab2 : 1 ≤ gramMean (fun s => (A s*B s)^2) := by
    have e (s) : (A s+B s)^4 + (A s-B s)^4 =
        2*(A s)^4 + 2*(B s)^4 + 12*(A s*B s)^2 := by ring
    have he := congrArg (fun F : (Fin m → Fin 6) → ℝ => gramMean F) (funext e)
    simp only [gramAdd, gramScale, a4, b4, p4, q4] at he
    nlinarith only [he, sq_nonneg c]
  have ab4 : gramMean (fun s => (A s*B s)^4) ≤ 105 := by
    have hh := gramMono (f := fun s => (A s*B s)^4)
      (g := fun s => (1/2:ℝ)*(A s)^8 + (1/2:ℝ)*(B s)^8)
      (fun s => by nlinarith only [sq_nonneg ((A s)^4-(B s)^4)])
    simp only [gramAdd, gramScale] at hh
    linarith only [hh,a8,b8]
  have certificate := gramMono
    (f := fun s => 192*(A s*B s)^2 - (A s*B s)^4 - 1024*(A s*B s))
    (g := fun s => 20480 * (if thresholdSign (A s) ≠ thresholdSign (B s) then 1 else 0))
    (fun s => gramMinorant (A s) (B s))
  simp only [gramSub, gramScale] at certificate
  change 87 ≤ 20480 * gramMean (fun s => if thresholdSign (A s) ≠ thresholdSign (B s)
    then 1 else 0)
  linarith only [certificate, ab, ab2, ab4]
```
