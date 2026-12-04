```lean
namespace FourCycleMask

-- Block states: uniform +/-, one-flip +/-, balanced adjacent, balanced opposite.
def blockSum (q : Fin 6) : ℤ := (![4,-4,2,-2,0,0] : Fin 6 → ℤ) q

def six (v : Fin 6 → ℤ) : ℤ :=
  v 0 + v 1 + 4*v 2 + 4*v 3 + 4*v 4 + 2*v 5

def Points : ℕ → Type
  | 0 => Unit
  | n+1 => Fin 6 × Points n

def scan : (n : ℕ) → ℤ → (Points n → ℤ) → ℤ
  | 0, k, f => f () * k
  | n+1, k, f =>
    scan n (k+4) (fun z => f (0,z)) + scan n (k-4) (fun z => f (1,z)) +
    4 * scan n (k+2) (fun z => f (2,z)) + 4 * scan n (k-2) (fun z => f (3,z)) +
    4 * scan n k (fun z => f (4,z)) + 2 * scan n k (fun z => f (5,z))

-- On each of these n blocks the sign cannot distinguish the two uniform states.
def Blind : (n : ℕ) → (Points n → ℤ) → Prop
  | 0, f => f () = 1 ∨ f () = -1
  | n+1, f => (∀ z, f (0,z) = f (1,z)) ∧ ∀ q, Blind n (fun z => f (q,z))

def cap : ℕ → ℤ → ℤ
  | 0, k => |k|
  | n+1, k => 8 * cap n k + 4 * cap n (k+2) + 4 * cap n (k-2)

theorem midpoint : ∀ (n : ℕ) (k t : ℤ) (f : Points n → ℤ),
    scan n (k+t) f + scan n (k-t) f = 2 * scan n k f
  | 0, k, t, f => by simp only [scan]; ring
  | n+1, k, t, f => by
    have H (q : Fin 6) (v : ℤ) :
        scan n (k+t+v) (fun z => f (q,z)) + scan n (k-t+v) (fun z => f (q,z)) =
          2 * scan n (k+v) (fun z => f (q,z)) := by
      rw [show k+t+v = k+v+t by ring, show k-t+v = k+v-t by ring]
      exact midpoint n (k+v) t _
    have h0 := H 0 4
    have h1 := H 1 (-4)
    have h2 := H 2 2
    have h3 := H 3 (-2)
    have h4 := H 4 0
    have h5 := H 5 0
    simp only [scan]
    simp only [sub_eq_add_neg, add_zero] at h0 h1 h2 h3 h4 h5 ⊢
    linarith only [h0,h1,h2,h3,h4,h5]

theorem scan_le : ∀ (n : ℕ) (k : ℤ) (f : Points n → ℤ),
    Blind n f → scan n k f ≤ cap n k
  | 0, k, f, h => by
    change f () * k ≤ |k|
    rcases h with h | h
    · simpa only [h, one_mul] using le_abs_self k
    · simpa only [h, neg_one_mul] using neg_le_abs k
  | n+1, k, f, h => by
    have he : (fun z => f (0,z)) = (fun z => f (1,z)) := funext h.1
    have H (q : Fin 6) (v : ℤ) := scan_le n v (fun z => f (q,z)) (h.2 q)
    have hm := midpoint n k 4 (fun z => f (1,z))
    simp only [scan, cap, he]
    linarith only [hm, H 1 k, H 2 (k+2), H 3 (k-2), H 4 k, H 5 k]

def outer (v : ℤ → Fin 6 → ℤ) : ℤ := six (v 1) + six (v (-1))

theorem six_mono (v w : Fin 6 → ℤ) (h : ∀ q, v q ≤ w q) : six v ≤ six w := by
  unfold six
  linarith only [h 0,h 1,h 2,h 3,h 4,h 5]

theorem template_bound (F : ℤ → Fin 6 → Points 4 → ℤ)
    (h : ∀ t q, Blind 4 (F t q)) :
    outer (fun t q => scan 4 (t + blockSum q) (F t q)) ≤ 2048 * 3003 := by
  calc
    _ ≤ outer (fun t q => cap 4 (t + blockSum q)) :=
      add_le_add (six_mono _ _ (fun q => scan_le 4 _ _ (h 1 q)))
        (six_mono _ _ (fun q => scan_le 4 _ _ (h (-1) q)))
    _ = _ := by decide +kernel

end FourCycleMask
```
