```lean
namespace SixfoldFiber

@[ext] structure Tail (R : Type*) where
  y : R
  z : R
  h : R
  u : R
  v : R
  t : R

@[ext] structure Chart (R : Type*) where
  y : R
  a : R
  r : R
  w : R
  q : R
  f : R

private def Tail.map {R S : Type*} (v : Tail R) (g : R → S) : Tail S :=
  ⟨g v.y, g v.z, g v.h, g v.u, g v.v, g v.t⟩

private def Chart.map {R S : Type*} (v : Chart R) (g : R → S) : Chart S :=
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

variable {R : Type*} [CommRing R]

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
  exact Tail.ext (congrArg Tail.y H) (mul_left_cancel₀ hx (congrArg Tail.z H))
    (mul_left_cancel₀ (pow_ne_zero 2 hx) (congrArg Tail.h H))
    (mul_left_cancel₀ (pow_ne_zero 6 hx) (congrArg Tail.u H))
    (mul_left_cancel₀ (pow_ne_zero 3 hx) (congrArg Tail.v H))
    (mul_left_cancel₀ (pow_ne_zero 2 hx) (congrArg Tail.t H))

-- A jet stores a polynomial value and a divided difference with step d.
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

-- All operations defining this family are polynomial, including at x = 0.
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

theorem act_F (k : Chart ℂ) (s x : ℂ) (p : Tail ℂ) :
    F x (act k s x p) = F x p := by
  by_cases hx : x = 0
  · simp [hx]
  exact congrArg Chart.f (act_encoded hx k s p)

theorem sixfold_fiber_translations {x : ℂ} (hx : x ≠ 0) (p q : Tail ℂ)
    (hf : F x p = F x q) : ∃ k : Chart ℂ, act k 1 x p = q := by
  let A := encode x p
  let B := encode x q
  let k : Chart ℂ := ⟨(B.y - A.y) / x ^ 7, (B.a - A.a) / x ^ 7,
    (B.r - A.r) / x ^ 7, (B.w - A.w) / x ^ 7, (B.q - A.q) / x ^ 7, 0⟩
  have m (a b : ℂ) : a + (x ^ 7 * 1) * ((b - a) / x ^ 7) = b := by
    field_simp [hx]
    <;> ring
  refine ⟨k, encode_injective hx ?_⟩
  rw [act_encoded hx]
  change step A k (x ^ 7 * 1) = B
  exact Chart.ext (m _ _) (m _ _) (m _ _) (m _ _) (m _ _) hf

end SixfoldFiber
```
