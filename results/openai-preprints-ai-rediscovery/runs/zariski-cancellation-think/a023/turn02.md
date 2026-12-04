```lean
namespace SixfoldTransverse

@[ext] structure Tail (R : Type*) where
  y : R
  z : R
  h : R
  u : R
  v : R
  t : R

abbrev Pt (R : Type*) := R × Tail R

variable {R : Type*} [CommRing R]

def a (p : Pt R) := p.1 * p.2.z - p.2.y ^ 2
def b (p : Pt R) := p.1 * p.2.h ^ 2 - 2 * p.2.y * p.2.z * p.2.h + p.2.z ^ 3
def r (p : Pt R) := p.1 * p.2.h - p.2.y * p.2.z
def F (p : Pt R) := a p * p.2.u + b p * p.2.v - p.2.t - r p * p.2.t ^ 2

private theorem syzygy (p : Pt R) : r p ^ 2 = p.1 * b p - p.2.z ^ 2 * a p := by
  unfold a b r
  ring

private def vt (A B D i j k s : R) (q : Tail R) : Tail R :=
  let T := q.t + s * (A * i + B * j)
  let S := 1 + D * (q.t + T)
  {q with t := T, u := q.u + s * (i * S + B * k), v := q.v + s * (j * S - A * k)}

def vertical (i j k s : R) (p : Pt R) : Pt R :=
  (p.1, vt (a p) (b p) (r p) i j k s p.2)

private theorem vt_add (A B D i j k s d : R) (q : Tail R) :
    vt A B D i j k d (vt A B D i j k s q) = vt A B D i j k (s + d) q := by
  apply Tail.ext <;> simp only [vt] <;> ring

private theorem vertical_add (i j k s d : R) (p : Pt R) :
    vertical i j k d (vertical i j k s p) = vertical i j k (s + d) p :=
  Prod.ext rfl (vt_add _ _ _ _ _ _ _ _ _)

private theorem vertical_zero (i j k : R) (p : Pt R) : vertical i j k 0 p = p := by
  apply Prod.ext
  · rfl
  · apply Tail.ext <;> simp [vertical, vt]

private theorem vertical_F (i j k s : R) (p : Pt R) :
    F (vertical i j k s p) = F p := by
  change a p * (vt (a p) (b p) (r p) i j k s p.2).u +
      b p * (vt (a p) (b p) (r p) i j k s p.2).v -
      (vt (a p) (b p) (r p) i j k s p.2).t -
      r p * (vt (a p) (b p) (r p) i j k s p.2).t ^ 2 = F p
  simp only [vt, F]
  ring

private def lead (q : Tail R) := q.z * q.u + q.h ^ 2 * q.v - q.h * q.t ^ 2
private def rest (q : Tail R) :=
  -(q.y ^ 2) * q.u + (-(2 * q.y * q.z * q.h) + q.z ^ 3) * q.v - q.t +
    q.y * q.z * q.t ^ 2

private theorem splitF (p : Pt R) : F p = p.1 * lead p.2 + rest p.2 := by
  unfold F a b r lead rest
  ring

private def rise (l s : R) (q : Tail R) := 2 * q.h * q.t + q.h * q.u * l * s

private def shift (l s : R) (q : Tail R) : Tail R :=
  {q with z := q.z + l * s * rise l s q, t := q.t + l * s * q.u}

private theorem lead_shift (l s : R) (q : Tail R) : lead (shift l s q) = lead q := by
  simp only [lead, shift, rise]
  ring

private theorem shift_add (l s d : R) (q : Tail R) :
    shift l d (shift l s q) = shift l (s + d) q := by
  apply Tail.ext <;> simp only [shift, rise] <;> ring

private def speed (l s : R) (q : Tail R) :=
  let Q := shift l s q
  q.u + (2 * q.y * q.h - (Q.z ^ 2 + Q.z * q.z + q.z ^ 2)) * rise l s q * q.v -
    q.y * (rise l s q * Q.t ^ 2 + q.z * q.u * (Q.t + q.t))

private theorem rest_shift (l s : R) (q : Tail R) :
    rest (shift l s q) + l * (s * speed l s q) = rest q := by
  simp only [rest, speed, shift, rise]
  ring

def horizontal (s : R) (p : Pt R) : Pt R :=
  (p.1 + s * speed (lead p.2) s p.2, shift (lead p.2) s p.2)

private theorem horizontal_F (s : R) (p : Pt R) : F (horizontal s p) = F p := by
  simp only [splitF, horizontal, lead_shift]
  linear_combination rest_shift (lead p.2) s p.2

private theorem horizontal_zero (p : Pt R) : horizontal 0 p = p := by
  apply Prod.ext
  · simp [horizontal]
  · apply Tail.ext <;> simp [horizontal, shift]

private theorem speed_add [IsDomain R] (l s d : R) (q : Tail R) :
    s * speed l s q + d * speed l d (shift l s q) = (s + d) * speed l (s + d) q := by
  by_cases hl : l = 0
  · subst l
    simp only [speed, shift, rise, zero_mul, mul_zero, add_zero]
    ring
  · apply mul_left_cancel₀ hl
    have h := rest_shift l d (shift l s q)
    rw [shift_add] at h
    linear_combination rest_shift l s q + h - rest_shift l (s + d) q

private theorem horizontal_add [IsDomain R] (s d : R) (p : Pt R) :
    horizontal d (horizontal s p) = horizontal (s + d) p := by
  apply Prod.ext
  · change (p.1 + s * speed (lead p.2) s p.2) +
        d * speed (lead (shift (lead p.2) s p.2)) d (shift (lead p.2) s p.2) =
      p.1 + (s + d) * speed (lead p.2) (s + d) p.2
    rw [lead_shift, add_assoc, speed_add]
  · change shift (lead (shift (lead p.2) s p.2)) d (shift (lead p.2) s p.2) =
      shift (lead p.2) (s + d) p.2
    rw [lead_shift, shift_add]

private def mark (p : Pt R) (s : R) : Pt R :=
  (p.1, {p.2 with u := s + r p * a p * s ^ 2, v := 0, t := a p * s})

private theorem solve_step (A B d du dv S : ℂ) (he : A * du + B * dv = d * S)
    (hz : A = 0 → B = 0 → d = 0 ∧ S = 1) :
    ∃ i j k : ℂ, A * i + B * j = d ∧ i * S + B * k = du ∧ j * S - A * k = dv := by
  by_cases hA : A = 0
  · subst A
    by_cases hB : B = 0
    · obtain ⟨hd, hS⟩ := hz rfl hB
      exact ⟨du, dv, 0, by simp [hB, hd, hS]⟩
    · have hj : B * (d / B) = d := by rw [mul_comm, div_mul_cancel₀ _ hB]
      have hk : B * (du / B) = du := by rw [mul_comm, div_mul_cancel₀ _ hB]
      refine ⟨0, d / B, du / B, by simp [hj], by simp [hk], ?_⟩
      apply mul_left_cancel₀ hB
      linear_combination S * hj - he
  · have hi : A * (d / A) = d := by rw [mul_comm, div_mul_cancel₀ _ hA]
    have hk : A * (-dv / A) = -dv := by rw [mul_comm, div_mul_cancel₀ _ hA]
    refine ⟨d / A, 0, -dv / A, by simp [hi], ?_, by simp [hk]⟩
    apply mul_left_cancel₀ hA
    linear_combination S * hi + B * hk - he

private theorem reach_mark (p : Pt ℂ) (hp : F p = 0) (s : ℂ) :
    ∃ i j k : ℂ, vertical i j k 1 p = mark p s := by
  let q := mark p s
  have hq : a p * q.2.u + b p * q.2.v - q.2.t - r p * q.2.t ^ 2 = 0 := by
    dsimp only [q, mark]
    ring
  have he : a p * (q.2.u - p.2.u) + b p * (q.2.v - p.2.v) =
      (q.2.t - p.2.t) * (1 + r p * (p.2.t + q.2.t)) := by
    unfold F at hp
    linear_combination hq - hp
  obtain ⟨i, j, k, hd, hu, hv⟩ := solve_step _ _ _ _ _ _ he (by
    intro ha hb
    have hr : r p = 0 := by simpa [ha, hb] using syzygy p
    have ht : p.2.t = 0 := by simpa [F, ha, hb, hr] using hp
    exact ⟨by simp [q, mark, ha, ht], by simp [hr]⟩)
  have hT : p.2.t + (a p * i + b p * j) = q.2.t := by rw [hd]; ring
  refine ⟨i, j, k, Prod.ext rfl ?_⟩
  change (vt (a p) (b p) (r p) i j k 1 p.2) = q.2
  apply Tail.ext
  · rfl
  · rfl
  · rfl
  · simp only [vt, one_mul, hT]
    linear_combination hu
  · simp only [vt, one_mul, hT]
    linear_combination hv
  · simpa only [vt, one_mul] using hT

private theorem transverse_mark (p : Pt ℂ) :
    ∃ s : ℂ, speed (lead (mark p s).2) 0 (mark p s).2 ≠ 0 := by
  by_contra! h
  have h₁ := h 1
  have h₂ := h (-1)
  have h₃ := h 2
  simp only [speed, shift, rise, mark, mul_zero, zero_mul, add_zero] at h₁ h₂ h₃
  have bad : (6 : ℂ) = 0 := by linear_combination 6 * h₁ - 2 * h₂ - h₃
  norm_num at bad

def flow (i j k s : R) (p : Pt R) : Pt R :=
  vertical i j k (-1) (horizontal s (vertical i j k 1 p))

private noncomputable def slopePoly (q : Tail ℂ) : Polynomial ℂ :=
  speed (Polynomial.C (lead q)) Polynomial.X
    ⟨Polynomial.C q.y, Polynomial.C q.z, Polynomial.C q.h,
     Polynomial.C q.u, Polynomial.C q.v, Polynomial.C q.t⟩

private theorem slopePoly_eval (q : Tail ℂ) (s : ℂ) :
    (slopePoly q).eval s = speed (lead q) s q := by
  simp [slopePoly, speed, shift, rise]

theorem sixfold_transverse_flow (p : Pt ℂ) (hp : F p = 0) :
    ∃ i j k : ℂ,
      (∀ q : Pt ℂ, flow i j k 0 q = q) ∧
      (∀ (s d : ℂ) (q : Pt ℂ), flow i j k d (flow i j k s q) = flow i j k (s + d) q) ∧
      (∀ (s : ℂ) (q : Pt ℂ), F (flow i j k s q) = F q) ∧
      ∃ g : Polynomial ℂ, g.eval 0 ≠ 0 ∧ ∀ s : ℂ, (flow i j k s p).1 = p.1 + s * g.eval s := by
  obtain ⟨t, ht⟩ := transverse_mark p
  obtain ⟨i, j, k, hijk⟩ := reach_mark p hp t
  refine ⟨i, j, k, ?_, ?_, ?_, slopePoly (vertical i j k 1 p).2, ?_, ?_⟩
  · intro q
    simp only [flow, horizontal_zero, vertical_add, add_neg_cancel, vertical_zero]
  · intro s d q
    simp only [flow, vertical_add, neg_add_cancel, vertical_zero, horizontal_add]
  · intro s q
    simp only [flow, vertical_F, horizontal_F]
  · rw [slopePoly_eval, hijk]
    exact ht
  · intro s
    rw [slopePoly_eval]
    rfl

theorem sixfold_flow_hits_every_x (p : Pt ℂ) (hp : F p = 0) :
    ∃ i j k : ℂ, ∀ c : ℂ, ∃ s : ℂ,
      (flow i j k s p).1 = c ∧ F (flow i j k s p) = 0 := by
  obtain ⟨i, j, k, _, _, hF, g, hg, hx⟩ := sixfold_transverse_flow p hp
  have hg' : g ≠ 0 := by
    intro hz
    exact hg (by simp [hz])
  refine ⟨i, j, k, fun c => ?_⟩
  let f := Polynomial.X * g + Polynomial.C (p.1 - c)
  have hpos : 0 < (Polynomial.X * g).natDegree := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hg', Polynomial.natDegree_X]
    omega
  have hd : f.natDegree = (Polynomial.X * g).natDegree :=
    Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hpos)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root f (by
    intro he
    have hz : f.natDegree = 0 := by simp [Polynomial.natDegree, he]
    omega)
  change (Polynomial.X * g + Polynomial.C (p.1 - c)).eval s = 0 at hs
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hs
  refine ⟨s, ?_, (hF s p).trans hp⟩
  rw [hx s]
  linear_combination hs

end SixfoldTransverse
```
