```lean
namespace QuinticFold

def h (K : ℕ) : ℤ := 2 * (((K : ℤ) - 34) / 2)
def excess (n K : ℕ) : ℤ := K - h K * n
def triples (K r : ℕ) (u : ℤ) : ℤ := 40*u - 2*K - 8*u*r
def quints (K r : ℕ) (u : ℤ) : ℤ := 16*u - K - triples K r u
def bmax (n K : ℕ) : ℤ := -(h K / 2) * (n-1 : ℕ)

def shellChar (n l j : ℕ) : ℤ :=
  ((List.range (j+1)).map fun t =>
    if t ≤ l then (-1 : ℤ)^t * j.choose t * (n-j).choose (l-t) else 0).sum

-- 32 times the number of negative l-sets.
def shell (n K r : ℕ) (u : ℤ) (l : ℕ) : ℤ :=
  16*(n.choose l : ℤ) - K*shellChar n l 1 -
    triples K r u * shellChar n l 3 - quints K r u * shellChar n l 5

def globalOK (n K r : ℕ) (u : ℤ) : Bool :=
  let m := excess n K
  let base := -h K * n.choose 2
  decide (5 ≤ n ∧ r ≤ n ∧ 0 ≤ m ∧
    base - m*(m-1) ≤ 3*triples K r u ∧ 3*triples K r u ≤ base ∧
    (m < n → (bmax n K + 2*h K) % 4 = 0)) &&
  (List.range 5).all fun l =>
    let z := shell n K r u l
    decide (z % 32 = 0 ∧ 0 ≤ z ∧ z ≤ 32*(n.choose l : ℤ))

-- Starting at D=0, D is 32 times the number of negative l-sets containing i.
def checkLayers (n K r : ℕ) (u a B e : ℤ) : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | t+1, l, D =>
    let Q := 16*u*e-a-B
    let v := a*((n-1).choose l : ℤ) + B*shellChar (n-1) l 2 + Q*shellChar (n-1) l 4
    let D' := shell n K r u l - D + 2*v
    let S := shell n K r u (l+1)
    decide (D' % 32 = 0 ∧ 0 ≤ D' ∧ D' ≤ S ∧ D' ≤ 32*((n-1).choose l : ℤ) ∧
      S-D' ≤ 32*((n-1).choose (l+1) : ℤ)) &&
    checkLayers n K r u t (l+1) D'

-- These linear forms are strictly above their own putative means on every surviving row.
def lin (n r : ℕ) (a B e : ℤ) : ℤ :=
  if n = 12 then a-2*e else if n = 13 ∧ r = 4 then B+6*a-8*e else a

def checkCase (n K r : ℕ) (u : ℤ) : Bool :=
  if globalOK n K r u then
    let m := (excess n K).toNat
    (List.range (m+1)).all fun x =>
      let a := h K + x
      (List.range (min ((n-1)*x) (m-x) + 1)).all fun y =>
        let B := bmax n K - y
        [0,1].all fun e =>
          if (B+2*a)%4 = 0 && checkLayers n K r u a B e 4 0 0 then
            decide ((n : ℤ)*lin n r a B e > lin n r K (3*triples K r u) r)
          else true
  else true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem quintic_fold_screen :
    ∀ (n : Fin 22) (k : Fin 8) (r : Fin 22) (v : Bool),
      checkCase n (36+k.val) r (if v then -1 else 1) = true := by
  decide +kernel

theorem lin_sum {n r : ℕ} (a B e : Fin n → ℤ) :
    ∑ i, lin n r (a i) (B i) (e i) =
      lin n r (∑ i, a i) (∑ i, B i) (∑ i, e i) := by
  by_cases hn : n = 12 <;> by_cases hr : n = 13 ∧ r = 4 <;>
    simp [lin, hn, hr, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

end QuinticFold
```
