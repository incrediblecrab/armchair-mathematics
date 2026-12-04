```lean
namespace SixfoldOrbit

set_option maxHeartbeats 2000000

@[ext] structure Tail (R : Type*) where
  y : R
  z : R
  h : R
  u : R
  v : R
  t : R

abbrev Pt (R : Type*) := R × Tail R

private def Tail.map {R S : Type*} (p : Tail R) (g : R → S) : Tail S :=
  ⟨g p.y, g p.z, g p.h, g p.u, g p.v, g p.t⟩

variable {R : Type*} [CommRing R]

namespace Transverse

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

theorem flow_zero (i j k : ℂ) (p : Pt ℂ) : flow i j k 0 p = p := by
  simp only [flow, horizontal_zero, vertical_add, add_neg_cancel, vertical_zero]

theorem flow_add (i j k s d : ℂ) (p : Pt ℂ) :
    flow i j k d (flow i j k s p) = flow i j k (s + d) p := by
  simp only [flow, vertical_add, neg_add_cancel, vertical_zero, horizontal_add]

theorem flow_F (i j k s : ℂ) (p : Pt ℂ) : F (flow i j k s p) = F p := by
  simp only [flow, vertical_F, horizontal_F]

private noncomputable def slopePoly (q : Tail ℂ) : Polynomial ℂ :=
  speed (Polynomial.C (lead q)) Polynomial.X
    ⟨Polynomial.C q.y, Polynomial.C q.z, Polynomial.C q.h,
     Polynomial.C q.u, Polynomial.C q.v, Polynomial.C q.t⟩

private theorem slopePoly_eval (q : Tail ℂ) (s : ℂ) :
    (slopePoly q).eval s = speed (lead q) s q := by
  simp [slopePoly, speed, shift, rise]

theorem hits_every_x (p : Pt ℂ) (hp : F p = 0) :
    ∃ i j k : ℂ, ∀ c : ℂ, ∃ s : ℂ,
      (flow i j k s p).1 = c ∧ F (flow i j k s p) = 0 := by
  obtain ⟨t, ht⟩ := transverse_mark p
  obtain ⟨i, j, k, hijk⟩ := reach_mark p hp t
  let g := slopePoly (vertical i j k 1 p).2
  have hg : g.eval 0 ≠ 0 := by
    dsimp only [g]
    rw [slopePoly_eval, hijk]
    exact ht
  have hx (s : ℂ) : (flow i j k s p).1 = p.1 + s * g.eval s := by
    dsimp only [g]
    rw [slopePoly_eval]
    rfl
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
  refine ⟨s, ?_, (flow_F i j k s p).trans hp⟩
  rw [hx s]
  linear_combination hs

end Transverse

namespace Fiber

@[ext] structure Chart (R : Type*) where
  y : R
  a : R
  r : R
  w : R
  q : R
  f : R

private def Chart.map {S B : Type*} (v : Chart S) (g : S → B) : Chart B :=
  ⟨g v.y, g v.a, g v.r, g v.w, g v.q, g v.f⟩

private def tn {S : Type*} [Add S] [Sub S] [Mul S] (x r p q : S) :=
  x * p + r * (r * q - p * p)

private def vn {S : Type*} [Add S] [Sub S] [Mul S] (x r p q : S) :=
  x * x * q + (x * p + tn x r p q) * (r * q - p * p)

private def decode {S : Type*} [Add S] [Sub S] [Mul S] (x : S) (c : Chart S) : Tail S :=
  let z := c.a + c.y * c.y
  let p := c.a * c.w - x * c.f
  let v := vn x c.r p c.q
  ⟨c.y, z, x * c.r + c.y * z, x * x * x * x * x * c.w - z * z * v,
    v, tn x c.r p c.q⟩

private theorem decode_map {S B : Type*} [Add S] [Sub S] [Mul S] [Add B] [Sub B] [Mul B]
    (g : S → B) (ha : ∀ a b, g (a + b) = g a + g b)
    (hs : ∀ a b, g (a - b) = g a - g b) (hm : ∀ a b, g (a * b) = g a * g b)
    (x : S) (c : Chart S) :
    (decode x c).map g = decode (g x) (c.map g) := by
  apply Tail.ext <;> simp only [decode, vn, tn, Tail.map, Chart.map, ha, hs, hm]

private def a (x : R) (p : Tail R) := x * p.z - p.y ^ 2
private def b (x : R) (p : Tail R) := x * p.h ^ 2 - 2 * p.y * p.z * p.h + p.z ^ 3
private def r (x : R) (p : Tail R) := x * p.h - p.y * p.z
private def w (x : R) (p : Tail R) := x * p.u + p.z ^ 2 * p.v

def F (x : R) (p : Tail R) := a x p * p.u + b x p * p.v - p.t - r x p * p.t ^ 2

private def pc (x r t v : R) := x * t + r * (x * t ^ 2 - r * v)
private def qc (x r t v : R) := x * v + (pc x r t v + x * t) * (x * t ^ 2 - r * v)

private theorem pc_id (x : R) (p : Tail R) :
    a x p * w x p - x * F x p = pc x (r x p) p.t p.v := by
  unfold F pc a b r w
  ring

private theorem unT (x r t v : R) :
    tn x r (pc x r t v) (qc x r t v) = x ^ 2 * t := by
  unfold tn qc pc
  ring

private theorem unV (x r t v : R) :
    vn x r (pc x r t v) (qc x r t v) = x ^ 3 * v := by
  unfold vn tn qc pc
  ring

private def encode (x : R) (p : Tail R) : Chart R :=
  ⟨p.y, a x p, r x p, w x p, qc x (r x p) p.t p.v, F x p⟩

private def scale (x : R) (p : Tail R) : Tail R :=
  ⟨p.y, x * p.z, x ^ 2 * p.h, x ^ 6 * p.u, x ^ 3 * p.v, x ^ 2 * p.t⟩

private theorem decode_encode (x : R) (p : Tail R) :
    decode x (encode x p) = scale x p := by
  have hz : a x p + p.y * p.y = x * p.z := by unfold a; ring
  apply Tail.ext <;>
    simp only [decode, encode, pc_id, unT, unV, hz, scale] <;>
    dsimp only [r, w] <;> ring

private theorem inverse_pair {x r p q t v : ℂ} (hx : x ≠ 0)
    (ht : x ^ 2 * t = tn x r p q) (hv : x ^ 3 * v = vn x r p q) :
    pc x r t v = p ∧ qc x r t v = q := by
  let E := r * q - p * p
  change x ^ 2 * t = x * p + r * E at ht
  change x ^ 3 * v = x * x * q + (x * p + (x * p + r * E)) * E at hv
  have hD : x * (x * t ^ 2 - r * v) = -E := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    calc
      _ = (x ^ 2 * t) ^ 2 - r * (x ^ 3 * v) := by ring
      _ = x ^ 2 * (-E) := by rw [ht, hv]; dsimp [E]; ring
  have hP : pc x r t v = p := by
    apply mul_left_cancel₀ hx
    unfold pc
    linear_combination ht + r * hD
  refine ⟨hP, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  unfold qc
  rw [hP]
  linear_combination hv + x * (p + x * t) * hD - E * ht

private theorem encode_of_scaled {x : ℂ} (hx : x ≠ 0) (p : Tail ℂ) (c : Chart ℂ)
    (H : scale x p = decode x c) : encode x p = c := by
  let P := c.a * c.w - x * c.f
  have hy : p.y = c.y := congrArg Tail.y H
  have hz : x * p.z = c.a + c.y * c.y := congrArg Tail.z H
  have hh : x ^ 2 * p.h = x * c.r + c.y * (c.a + c.y * c.y) := congrArg Tail.h H
  have ht : x ^ 2 * p.t = tn x c.r P c.q := congrArg Tail.t H
  have hv : x ^ 3 * p.v = vn x c.r P c.q := congrArg Tail.v H
  have hu : x ^ 6 * p.u = x * x * x * x * x * c.w -
      (c.a + c.y * c.y) * (c.a + c.y * c.y) * vn x c.r P c.q := congrArg Tail.u H
  have hA : a x p = c.a := by unfold a; rw [hz, hy]; ring
  have hR : r x p = c.r := by
    rw [← hz, ← hy] at hh
    apply mul_left_cancel₀ hx
    unfold r
    linear_combination hh
  have hW : w x p = c.w := by
    rw [← hz, ← hv] at hu
    apply mul_left_cancel₀ (pow_ne_zero 5 hx)
    unfold w
    linear_combination hu
  obtain ⟨hP, hQ⟩ := inverse_pair hx ht hv
  have hf : F x p = c.f := by
    have he := pc_id x p
    rw [hA, hW, hR, hP] at he
    dsimp only [P] at he
    apply mul_left_cancel₀ hx
    linear_combination -he
  refine Chart.ext hy hA hR hW ?_ hf
  change qc x (r x p) p.t p.v = c.q
  rw [hR, hQ]

private theorem encode_injective {x : ℂ} (hx : x ≠ 0) : Function.Injective (encode x) := by
  intro p q he
  have H := (decode_encode x p).symm.trans ((congrArg (decode x) he).trans (decode_encode x q))
  have hy := congrArg (fun v : Tail ℂ => v.y) H
  have hz := congrArg (fun v : Tail ℂ => v.z) H
  have hh := congrArg (fun v : Tail ℂ => v.h) H
  have hu := congrArg (fun v : Tail ℂ => v.u) H
  have hv := congrArg (fun v : Tail ℂ => v.v) H
  have ht := congrArg (fun v : Tail ℂ => v.t) H
  exact Tail.ext hy (mul_left_cancel₀ hx hz) (mul_left_cancel₀ (pow_ne_zero 2 hx) hh)
    (mul_left_cancel₀ (pow_ne_zero 6 hx) hu) (mul_left_cancel₀ (pow_ne_zero 3 hx) hv)
    (mul_left_cancel₀ (pow_ne_zero 2 hx) ht)

private structure Jet {S : Type*} (d : S) where
  base : S
  vel : S

private instance {d : R} : Add (Jet d) :=
  ⟨fun u v => ⟨u.base + v.base, u.vel + v.vel⟩⟩
private instance {d : R} : Sub (Jet d) :=
  ⟨fun u v => ⟨u.base - v.base, u.vel - v.vel⟩⟩
private instance {d : R} : Mul (Jet d) :=
  ⟨fun u v => ⟨u.base * v.base, u.base * v.vel + u.vel * v.base + d * u.vel * v.vel⟩⟩

private def terminal {d : R} (u : Jet d) := u.base + d * u.vel

private theorem terminal_add {d : R} (u v : Jet d) :
    terminal (u + v) = terminal u + terminal v := by
  change u.base + v.base + d * (u.vel + v.vel) = _
  unfold terminal
  ring

private theorem terminal_sub {d : R} (u v : Jet d) :
    terminal (u - v) = terminal u - terminal v := by
  change u.base - v.base + d * (u.vel - v.vel) = _
  unfold terminal
  ring

private theorem terminal_mul {d : R} (u v : Jet d) :
    terminal (u * v) = terminal u * terminal v := by
  change u.base * v.base + d * (u.base * v.vel + u.vel * v.base + d * u.vel * v.vel) = _
  unfold terminal
  ring

private def step (c k : Chart R) (s : R) : Chart R :=
  ⟨c.y + s * k.y, c.a + s * k.a, c.r + s * k.r,
    c.w + s * k.w, c.q + s * k.q, c.f⟩

private def seed (x : R) (c k : Chart R) (s : R) : Chart (Jet (x ^ 7)) :=
  ⟨⟨c.y, s * k.y⟩, ⟨c.a, s * k.a⟩, ⟨c.r, s * k.r⟩,
    ⟨c.w, s * k.w⟩, ⟨c.q, s * k.q⟩, ⟨c.f, 0⟩⟩

private def traceJ (x : R) (k : Chart R) (s : R) (p : Tail R) : Tail (Jet (x ^ 7)) :=
  decode ⟨x, 0⟩ (seed x (encode x p) k s)

private theorem trace_start (x : R) (k : Chart R) (s : R) (p : Tail R) :
    (traceJ x k s p).map Jet.base = scale x p := by
  unfold traceJ
  rw [decode_map (Jet.base : Jet (x ^ 7) → R) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)]
  exact decode_encode x p

private theorem trace_end (x : R) (k : Chart R) (s : R) (p : Tail R) :
    (traceJ x k s p).map terminal = decode x (step (encode x p) k (x ^ 7 * s)) := by
  have H : (seed x (encode x p) k s).map terminal = step (encode x p) k (x ^ 7 * s) := by
    apply Chart.ext <;> simp only [seed, step, Chart.map, terminal] <;> ring
  unfold traceJ
  rw [decode_map (terminal : Jet (x ^ 7) → R) terminal_add terminal_sub terminal_mul, H]
  change decode (x + x ^ 7 * 0) _ = _
  rw [mul_zero, add_zero]

private def update (x : R) (p : Tail R) (j : Tail (Jet (x ^ 7))) : Tail R :=
  ⟨p.y + x ^ 7 * j.y.vel, p.z + x ^ 6 * j.z.vel, p.h + x ^ 5 * j.h.vel,
    p.u + x * j.u.vel, p.v + x ^ 4 * j.v.vel, p.t + x ^ 5 * j.t.vel⟩

private def bump (x : R) (p : Tail R) (j : Tail (Jet (x ^ 7))) : Tail R :=
  ⟨p.y + x ^ 7 * j.y.vel, p.z + x ^ 7 * j.z.vel, p.h + x ^ 7 * j.h.vel,
    p.u + x ^ 7 * j.u.vel, p.v + x ^ 7 * j.v.vel, p.t + x ^ 7 * j.t.vel⟩

private theorem scaled_update (x : R) (p : Tail R) (j : Tail (Jet (x ^ 7)))
    (H : j.map Jet.base = scale x p) :
    scale x (update x p j) = j.map terminal := by
  calc
    _ = bump x (scale x p) j := by apply Tail.ext <;> dsimp only [scale, update, bump] <;> ring
    _ = _ := by rw [← H]; rfl

def act (k : Chart R) (s x : R) (p : Tail R) : Tail R :=
  update x p (traceJ x k s p)

@[simp] private theorem act_origin (k : Chart R) (s : R) (p : Tail R) :
    act k s 0 p = p := by
  apply Tail.ext <;> simp [act, update]

private theorem act_encoded {x : ℂ} (hx : x ≠ 0) (k : Chart ℂ) (s : ℂ) (p : Tail ℂ) :
    encode x (act k s x p) = step (encode x p) k (x ^ 7 * s) :=
  encode_of_scaled hx _ _ ((scaled_update x p _ (trace_start x k s p)).trans (trace_end x k s p))

theorem act_zero (k : Chart ℂ) (x : ℂ) (p : Tail ℂ) : act k 0 x p = p := by
  by_cases hx : x = 0
  · simp [hx]
  apply encode_injective hx
  rw [act_encoded hx]
  apply Chart.ext <;> simp [step]

theorem act_add (k : Chart ℂ) (s d x : ℂ) (p : Tail ℂ) :
    act k d x (act k s x p) = act k (s + d) x p := by
  by_cases hx : x = 0
  · simp [hx]
  apply encode_injective hx
  simp only [act_encoded hx]
  apply Chart.ext <;> simp only [step] <;> ring

private theorem encode_last (x : R) (p : Tail R) : (encode x p).f = F x p := rfl
private theorem step_last (c k : Chart R) (s : R) : (step c k s).f = c.f := rfl

theorem act_F (k : Chart ℂ) (s x : ℂ) (p : Tail ℂ) :
    F x (act k s x p) = F x p := by
  by_cases hx : x = 0
  · subst x
    rw [act_origin]
  have H := congrArg (fun c : Chart ℂ => c.f) (act_encoded hx k s p)
  simpa only [step_last, encode_last] using H

theorem sixfold_fiber_translations {x : ℂ} (hx : x ≠ 0) (p q : Tail ℂ)
    (hf : F x p = F x q) : ∃ k : Chart ℂ, act k 1 x p = q := by
  let A := encode x p
  let B := encode x q
  let k : Chart ℂ := ⟨(B.y - A.y) / x ^ 7, (B.a - A.a) / x ^ 7,
    (B.r - A.r) / x ^ 7, (B.w - A.w) / x ^ 7, (B.q - A.q) / x ^ 7, 0⟩
  have m (a b : ℂ) : a + (x ^ 7 * 1) * ((b - a) / x ^ 7) = b := by
    rw [mul_one, mul_comm (x ^ 7) ((b - a) / x ^ 7), div_mul_cancel₀ _ (pow_ne_zero 7 hx)]
    ring
  refine ⟨k, encode_injective hx ?_⟩
  rw [act_encoded hx]
  change step A k (x ^ 7 * 1) = B
  exact Chart.ext (m _ _) (m _ _) (m _ _) (m _ _) (m _ _) hf

end Fiber

def fiberFlow (k : Fiber.Chart R) (s : R) (p : Pt R) : Pt R :=
  (p.1, Fiber.act k s p.1 p.2)

theorem fiberFlow_zero (k : Fiber.Chart ℂ) (p : Pt ℂ) : fiberFlow k 0 p = p :=
  Prod.ext rfl (Fiber.act_zero k p.1 p.2)

theorem fiberFlow_add (k : Fiber.Chart ℂ) (s d : ℂ) (p : Pt ℂ) :
    fiberFlow k d (fiberFlow k s p) = fiberFlow k (s + d) p :=
  Prod.ext rfl (Fiber.act_add k s d p.1 p.2)

theorem fiberFlow_F (k : Fiber.Chart ℂ) (s : ℂ) (p : Pt ℂ) :
    Transverse.F (fiberFlow k s p) = Transverse.F p :=
  Fiber.act_F k s p.1 p.2

private theorem connect_at_one (p q : Pt ℂ) (hp : p.1 = 1) (hq : q.1 = 1)
    (hF : Transverse.F p = Transverse.F q) :
    ∃ k : Fiber.Chart ℂ, fiberFlow k 1 p = q := by
  have H : Fiber.F p.1 p.2 = Fiber.F q.1 q.2 := hF
  rw [hp, hq] at H
  obtain ⟨k, hk⟩ := Fiber.sixfold_fiber_translations one_ne_zero p.2 q.2 H
  refine ⟨k, Prod.ext (hp.trans hq.symm) ?_⟩
  change Fiber.act k 1 p.1 p.2 = q.2
  rw [hp]
  exact hk

theorem sixfold_three_flow_transitivity (p q : Pt ℂ)
    (hp : Transverse.F p = 0) (hq : Transverse.F q = 0) :
    ∃ (i j k i' j' k' s d : ℂ) (u : Fiber.Chart ℂ),
      Transverse.flow i' j' k' (-d) (fiberFlow u 1 (Transverse.flow i j k s p)) = q := by
  obtain ⟨i, j, k, h₁⟩ := Transverse.hits_every_x p hp
  obtain ⟨s, hs, hFs⟩ := h₁ 1
  obtain ⟨i', j', k', h₂⟩ := Transverse.hits_every_x q hq
  obtain ⟨d, hd, hFd⟩ := h₂ 1
  obtain ⟨u, hu⟩ := connect_at_one (Transverse.flow i j k s p)
    (Transverse.flow i' j' k' d q) hs hd (hFs.trans hFd.symm)
  refine ⟨i, j, k, i', j', k', s, d, u, ?_⟩
  calc
    _ = Transverse.flow i' j' k' (-d) (Transverse.flow i' j' k' d q) :=
      congrArg (Transverse.flow i' j' k' (-d)) hu
    _ = q := by rw [Transverse.flow_add, add_neg_cancel, Transverse.flow_zero]

end SixfoldOrbit
```
