```lean
namespace ParityMaj

structure Q4 where
  z : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
deriving DecidableEq, BEq

def plus (x y : Q4) : Q4 :=
  ⟨x.z+y.z, x.a+y.a, x.b+y.b, x.c+y.c⟩

def scale (w : ℕ) (x : Q4) : Q4 :=
  ⟨w*x.z, w*x.a, w*x.b, w*x.c⟩

def total (x : Q4) : ℕ := x.z+x.a+x.b+x.c

def down (x : Q4) : List Q4 :=
  (if x.z > 0 then [⟨x.z-1,x.a,x.b,x.c⟩] else []) ++
  (if x.a > 0 then [⟨x.z,x.a-1,x.b,x.c⟩] else []) ++
  (if x.b > 0 then [⟨x.z,x.a,x.b-1,x.c⟩] else []) ++
  (if x.c > 0 then [⟨x.z,x.a,x.b,x.c-1⟩] else [])

def oddRow : ℕ → List ℤ
  | 11 => [924,-84,28,-20,28,-84,924]
  | 13 => [3432,-264,72,-40,40,-72,264,-3432]
  | 15 => [12870,-858,198,-90,70,-90,198,-858,12870]
  | _ => []

def coef (n k : ℕ) : ℤ :=
  if k % 2 = 0 then 0 else (oddRow n).getD (k/2) 0

def rowOK (n : ℕ) : Bool :=
  decide (coef n 1 = ((n+1).choose ((n+1)/2) : ℤ)) &&
    (List.range ((n+1)/2)).all fun j =>
      let k := 2*j+1
      decide (((n+1-k : ℕ) : ℤ) * coef n (k+2) = -(k : ℤ) * coef n k)

def aliasNum (n : ℕ) (N k : Q4) (e h : ℤ) : ℤ :=
  coef n (total k) +
    e * coef n (k.z+(N.a-k.a)+k.b+(N.c-k.c)+1) +
    h * coef n (k.z+k.a+(N.b-k.b)+(N.c-k.c)+1) +
    e*h * coef n (k.z+(N.a-k.a)+(N.b-k.b)+k.c+2)

def masses (N : Q4) (v : Q4 → ℤ) : Q4 :=
  ⟨N.z*(v ⟨1,0,0,0⟩).natAbs, N.a*(v ⟨0,1,0,0⟩).natAbs,
   N.b*(v ⟨0,0,1,0⟩).natAbs, N.c*(v ⟨0,0,0,1⟩).natAbs⟩

-- b_j is class size times absolute singleton numerator.
-- K_j is the total, over a mixture of mass W, of class-j inclusion counts.
def energyOK (den W : ℕ) (b K : Q4) : Bool :=
  let Z := max 1 K.z
  let A := max 1 K.a
  let B := max 1 K.b
  let C := max 1 K.c
  decide (0 < W ∧
    (b.z = 0 ∨ 0 < K.z) ∧ (b.a = 0 ∨ 0 < K.a) ∧
    (b.b = 0 ∨ 0 < K.b) ∧ (b.c = 0 ∨ 0 < K.c) ∧
    W*(b.z^2*A*B*C + b.a^2*Z*B*C + b.b^2*Z*A*C + b.c^2*Z*A*B)
      ≤ den^2*Z*A*B*C)

def orbitSize (N k : Q4) : ℕ :=
  (N.z.choose (N.z-k.z)) * (N.a.choose (N.a-k.a)) *
  (N.b.choose (N.b-k.b)) * (N.c.choose (N.c-k.c))

def poolOK (den : ℕ) (N b : Q4) (pool : List Q4) : Bool :=
  let wk := pool.map fun k => (orbitSize N k, k)
  let W := (wk.map Prod.fst).sum
  let K := wk.foldl (fun acc p => plus acc (scale p.1 p.2)) ⟨0,0,0,0⟩
  energyOK den W b K

def gateOK (n : ℕ) (N : Q4) (e h : ℤ) : Bool :=
  let v := fun k => aliasNum n N k e h
  if v N ≠ 0 then true else
    let den := 2^(n+1)
    let b := masses N v
    let first := down N
    let high := (first ++ (first.flatMap down).eraseDups).filter fun k => v k != 0
    high.any (fun k => energyOK den 1 b k) ||
      high.any (fun k => high.any fun l => energyOK den 2 b (plus k l)) ||
      poolOK den N b high ||
      poolOK den N b (high.filter fun k => total k == n-1)

def allProfilesOK (n : ℕ) : Bool :=
  rowOK n && (List.range (n+1)).all fun z =>
    (List.range (n-z+1)).all fun a =>
      (List.range (n-z-a+1)).all fun b =>
        let N : Q4 := ⟨z,a,b,n-z-a-b⟩
        gateOK n N (-1) (-1) && gateOK n N (-1) 1 &&
          gateOK n N 1 (-1) && gateOK n N 1 1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem finite_orbit_certificates :
    allProfilesOK 11 = true ∧ allProfilesOK 13 = true ∧ allProfilesOK 15 = true := by
  decide +kernel

end ParityMaj
```
