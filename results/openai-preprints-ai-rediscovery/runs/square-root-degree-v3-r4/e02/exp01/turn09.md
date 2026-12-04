```lean
namespace QuinticFold

def h (K : ℕ) : ℤ := 2 * (((K : ℤ) - 34) / 2)
def excess (n K : ℕ) : ℤ := K - h K * n
def triples (K r : ℕ) (u : ℤ) : ℤ := 40*u - 2*K - 8*u*r
def quints (K r : ℕ) (u : ℤ) : ℤ := 16*u - K - triples K r u
def bmax (n K : ℕ) : ℤ := -(h K / 2) * (n-1 : ℕ)

theorem pair_even {T U : ℤ} (hp : 8 ∣ T + U) (ht : 4 ∣ T + 3*U) :
    2 ∣ T := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := ht
  exact ⟨6*p-q, by linarith⟩

theorem fold_pair {K : ℕ} {a b T : ℤ} (ht : 2 ∣ T)
    (hp : (K : ℤ) + T ≤ 35)
    (hi : (K : ℤ) - 2*a - T ≤ 35) (hj : (K : ℤ) - 2*b - T ≤ 35) :
    h K - 2*min a b ≤ T ∧ T ≤ -(h K) := by
  obtain ⟨t, rfl⟩ := ht
  unfold h
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    omega
  · rw [min_eq_right hba]
    omega

theorem row_congr {a B Q : ℤ} (h₁ : 16 ∣ a+B+Q) (h₂ : 8 ∣ 2*B+4*Q) :
    (B+2*a) % 4 = 0 := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  have hz : B+2*a = 4*(8*p-q) := by linarith
  simp [hz]

theorem screen_ranges {n K : ℕ} (hn : 5 ≤ n) (hk : 36 ≤ K)
    (hm : 0 ≤ excess n K) : n < 22 ∧ K < 44 := by
  have hh : (K : ℤ)-35 ≤ h K ∧ 2 ≤ h K := by unfold h; omega
  have hnz : (5 : ℤ) ≤ n := by exact_mod_cast hn
  have hp : 5*h K ≤ (n : ℤ)*h K :=
    mul_le_mul_of_nonneg_right hnz (by omega)
  have hq : (2 : ℤ)*n ≤ h K*n :=
    mul_le_mul_of_nonneg_right hh.2 (by positivity)
  rw [mul_comm (n : ℤ) (h K)] at hp
  unfold excess at hm
  omega

def shellChar (n l j : ℕ) : ℤ :=
  ((List.range (j+1)).map fun t =>
    if t ≤ l then (-1 : ℤ)^t * j.choose t * (n-j).choose (l-t) else 0).sum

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

def checkLayers (n K r : ℕ) (u a B e : ℤ) : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | t+1, l, D =>
    let Q := 16*u*e-a-B
    let v := a*((n-1).choose l : ℤ) + B*shellChar (n-1) l 2 + Q*shellChar (n-1) l 4
    let D' := shell n K r u l - D + 2*v
    let S := shell n K r u (l+1)
    decide (D' % 32 = 0 ∧ 0 ≤ D' ∧ D' ≤ S ∧ D' ≤ 32*((n-1).choose l : ℤ) ∧
      S-D' ≤ 32*((n-1).choose (l+1) : ℤ)) &&
    checkLayers n K r u a B e t (l+1) D'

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

theorem no_profile {n K r : ℕ} {u : ℤ}
    (hn : 5 ≤ n) (hk : 36 ≤ K) (hm : 0 ≤ excess n K)
    (hr : r ≤ n) (hu : u = -1 ∨ u = 1) (hg : globalOK n K r u = true)
    (x y : Fin n → ℕ) (e : Fin n → ℤ)
    (hx : ∀ i, x i ≤ (excess n K).toNat)
    (hy : ∀ i, y i ≤ min ((n-1)*x i) ((excess n K).toNat-x i))
    (he : ∀ i, e i = 0 ∨ e i = 1)
    (hc : ∀ i, (bmax n K - y i + 2*(h K + x i)) % 4 = 0)
    (hl : ∀ i, checkLayers n K r u (h K+x i) (bmax n K-y i) (e i) 4 0 0 = true)
    (hs₁ : ∑ i, (h K + x i) = K)
    (hs₃ : ∑ i, (bmax n K - y i) = 3*triples K r u)
    (hsₑ : ∑ i, e i = r) : False := by
  obtain ⟨hn', hk'⟩ := screen_ranges hn hk hm
  have hcase : checkCase n K r u = true := by
    have H := quintic_fold_screen ⟨n,hn'⟩ ⟨K-36,by omega⟩ ⟨r,by omega⟩
    have hK : 36 + (K-36) = K := by omega
    rcases hu with rfl | rfl
    · simpa [hK] using H true
    · simpa [hK] using H false
  simp only [checkCase, hg, ↓reduceIte, List.all_eq_true] at hcase
  have hp (i : Fin n) : lin n r K (3*triples K r u) r <
      n * lin n r (h K+x i) (bmax n K-y i) (e i) := by
    have hh := hcase (x i) (List.mem_range.mpr (by have := hx i; omega))
      (y i) (List.mem_range.mpr (by have := hy i; omega))
      (e i) (by rcases he i with hh | hh <;> simp [hh])
    simpa [hc i, hl i] using hh
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hsum := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
    Finset.univ_nonempty (fun i _ => hp i)
  have hrows := lin_sum (r := r) (fun i : Fin n => h K + x i)
    (fun i : Fin n => bmax n K - y i) e
  rw [hs₁, hs₃, hsₑ] at hrows
  rw [← Finset.mul_sum, hrows] at hsum
  simpa [nsmul_eq_mul] using hsum

end QuinticFold
```
