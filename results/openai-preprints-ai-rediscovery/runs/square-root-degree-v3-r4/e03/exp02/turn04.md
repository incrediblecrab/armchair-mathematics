```lean
namespace CubicPilot

private def popAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => x % 2 + popAux k (x / 2)

def wt (x : ℕ) : ℕ := popAux 9 x

def masks : List ℕ := (List.range 512).filter fun s => wt s == 1 || wt s == 3

def orbit (s t : ℕ) : ℕ :=
  (if wt s = 1 ∧ wt t = 1 then 0 else if wt s = 3 ∧ wt t = 3 then 4 else 2) +
    wt (s &&& t)

def wal (x s : ℕ) : ℤ := if wt (x &&& s) % 2 = 0 then 1 else -1

private def pairs (c : Fin 8) : List (ℕ × ℕ) :=
  masks.flatMap fun s => (masks.filter fun t => orbit s t == c.val).map fun t => (s,t)

def entry (x y : ℕ) (c : Fin 8) : ℤ :=
  ((pairs c).map fun p => wal x p.1 * wal y p.2).sum

def three (x y z : ℕ) (c : Fin 8) : ℤ := entry x y c + entry x z c + entry y z c

def objRow (c : Fin 8) : ℤ := if c = 0 then 72 else if c = 1 then 9 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem certInt (c : Fin 8) :
    3920 * objRow c =
    -4365 * entry 0 0 c - 4347 * entry 1 1 c - 756 * entry 7 7 c -
    1008 * three 0 3 255 c - 13248 * three 0 3 510 c -
    3780 * three 1 7 127 c - 1512 * three 1 15 497 c := by
  revert c
  decide +kernel

noncomputable def dot (v : Fin 8 → ℤ) (m : Fin 8 → ℝ) : ℝ := ∑ c, (v c : ℝ) * m c

theorem certificate (m : Fin 8 → ℝ) :
    10080 - 3920 * dot objRow m =
      1008 * (1 + dot (three 0 3 255) m) + 13248 * (1 + dot (three 0 3 510) m) +
      3780 * (1 + dot (three 1 7 127) m) + 1512 * (1 + dot (three 1 15 497) m) -
      4365 * (1 - dot (entry 0 0) m) - 4347 * (1 - dot (entry 1 1) m) -
      756 * (1 - dot (entry 7 7) m) := by
  have hc (c : Fin 8) :
      3920 * ((objRow c : ℤ) : ℝ) =
      -4365 * (entry 0 0 c : ℝ) - 4347 * (entry 1 1 c : ℝ) - 756 * (entry 7 7 c : ℝ) -
      1008 * (three 0 3 255 c : ℝ) - 13248 * (three 0 3 510 c : ℝ) -
      3780 * (three 1 7 127 c : ℝ) - 1512 * (three 1 15 497 c : ℝ) := by
    exact_mod_cast certInt c
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 8))) rfl
    (fun c _ => congrArg (fun r : ℝ => r * m c) (hc c))
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  unfold dot
  linarith only [h]

theorem bound (m : Fin 8 → ℝ) (hd : ∀ x, dot (entry x x) m = 1)
    (ht : ∀ x y z, 0 ≤ 1 + dot (three x y z) m) : dot objRow m ≤ 18 / 7 := by
  have h := certificate m
  rw [hd, hd, hd] at h
  linarith only [h, ht 0 3 255, ht 0 3 510, ht 1 7 127, ht 1 15 497]

theorem triangle_sos {R : Type*} [CommRing R] (u v w : R) :
    let q := 1 + u*v + u*w + v*w
    q*q - 4*q =
      (u^2-1)*(v+w)^2 + (v^2-1)*(w^2+2*u*w+1) + (w^2-1)*(2*u*v+2) := by
  dsimp
  ring

theorem square_to_convolution {α γ R : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]
    [CommRing R] (idx : α → α → γ) (e : γ) (w : α → R) (v : γ → R) (a : α → R)
    (h : ∀ i j, v (idx i j) = w i * w j) (he : v e = 1) :
    (∑ i, a i * w i)^2 - 1 =
      ∑ t, v t * ((∑ i, ∑ j, if idx i j = t then a i*a j else 0) -
        (if e = t then 1 else 0)) := by
  have exchange (b : γ → α → α → R) :
      (∑ t, ∑ i, ∑ j, b t i j) = ∑ i, ∑ j, ∑ t, b t i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  calc
    _ = (∑ i, ∑ j, v (idx i j) * (a i * a j)) - v e := by
      rw [he, pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [h]
      ring
    _ = _ := by
      symm
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_zero, mul_one]
      rw [exchange]
      simp

end CubicPilot
```
