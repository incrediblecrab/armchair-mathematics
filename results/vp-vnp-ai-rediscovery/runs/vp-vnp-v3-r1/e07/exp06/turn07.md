```lean
theorem satUnitTagFactor {K : Type} [CommSemiring K] {n : ℕ} (z q : Fin n → K) :
    (∑ a : Fin n → Bool,
      (∏ i, if a i then z i else 1) * ∏ i, if a i then 1 else q i) =
      ∏ i, (z i + q i) := by
  classical
  have hs : ∀ i, z i + q i = ∑ b : Bool, if b then z i else q i := by
    intro i
    simp [Fintype.sum_bool]
  simp_rw [hs]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases a i <;> simp

def satAliasSpike {K : Type} [Zero K] [One K] {n : ℕ} (i k : Fin n) : K :=
  if k = i then 1 else 0

theorem satAliasSpike_prod {K : Type} [CommSemiring K] {n : ℕ}
    (i : Fin n) (v : Fin n → K) :
    (∏ k, (1 + satAliasSpike i k * v k)) = 1 + v i := by
  classical
  refine (Finset.prod_eq_single i ?_ ?_).trans ?_
  · intro j _ hji
    simp [satAliasSpike, hji]
  · simp
  · simp [satAliasSpike]

theorem satAliasNoRead {K I : Type} [Field K] {n : ℕ}
    (L : (Fin n → K) → I → K) (V : Fin n → I → K)
    (i j : Fin n) (hij : i ≠ j) (hv : ∀ t, V i t = V j t) :
    ¬ ∃ read : (Fin n → K) → (I → K) → K, ∀ z q : Fin n → K,
      read z (fun t => L z t * ∏ k, (1 + q k * V k t)) = ∏ k, (z k + q k) := by
  classical
  rintro ⟨read, H⟩
  let z : Fin n → K := fun k => if k = i then 0 else 1
  have hone : (∏ k, (z k + satAliasSpike i k)) = 1 := by
    apply Finset.prod_eq_one
    intro k _
    by_cases h : k = i <;> simp [z, satAliasSpike, h]
  have hzero : (∏ k, (z k + satAliasSpike j k)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [z, satAliasSpike, hij]
  have heval :
      (fun t => L z t * ∏ k, (1 + satAliasSpike i k * V k t)) =
      (fun t => L z t * ∏ k, (1 + satAliasSpike j k * V k t)) := by
    funext t
    simp only [satAliasSpike_prod, hv]
  exact one_ne_zero (hone.symm.trans ((H z (satAliasSpike i)).symm.trans
    ((congrArg (read z) heval).trans ((H z (satAliasSpike j)).trans hzero))))

def satUnitLeft {K : Type} [Field K] {n : ℕ} (z : Fin n → K) (t : K) : K :=
  (∏ i, (1 + z i * t ^ (16 ^ i.val + 16 ^ (n + i.val)))) *
  (∏ i : Fin n, (1 + t ^ (16 ^ i.val))) *
  ∏ j : Fin n, (1 + t ^ (16 ^ (n + j.val))) * (1 + t ^ (2 * 16 ^ (n + j.val)))

def satUnitTable {K : Type} [Field K] {n : ℕ} (z q : Fin n → K) (t : K) : K :=
  satUnitLeft z t * ∏ j, (1 + q j * t ^ (4 * 16 ^ (n + j.val)))

theorem satUnitPeriodNoRead {K : Type} [Field K] {n e : ℕ}
    (he : 0 < e) (hen : e < n) (hp : ∀ t : K, t ^ (16 ^ e) = t) :
    ¬ ∃ read : (Fin n → K) → (K → K) → K, ∀ z q : Fin n → K,
      read z (satUnitTable z q) = ∏ i, (z i + q i) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨e, hen⟩
  apply satAliasNoRead (K := K) satUnitLeft
    (fun k : Fin n => fun t : K => t ^ (4 * 16 ^ (n + k.val))) i j
  · intro h
    have hh := congrArg Fin.val h
    change 0 = e at hh
    omega
  · intro t
    change t ^ (4 * 16 ^ (n + 0)) = t ^ (4 * 16 ^ (n + e))
    rw [Nat.add_zero, pow_add, ← Nat.mul_assoc, pow_mul, hp]

theorem satIterPower {K : Type} [Monoid K] (p r : ℕ) (hp : ∀ x : K, x ^ p = x)
    (x : K) : x ^ (p ^ r) = x := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_mul, ih, hp]

theorem satEvenFieldNoRead {K : Type} [Field K] [Fintype K] {n d e : ℕ}
    (hc : Fintype.card K = 2 ^ d) (he : 0 < e) (hen : e < n) (hd : d ∣ 4 * e) :
    ¬ ∃ read : (Fin n → K) → (K → K) → K, ∀ z q : Fin n → K,
      read z (satUnitTable z q) = ∏ i, (z i + q i) := by
  apply satUnitPeriodNoRead he hen
  intro x
  obtain ⟨r, hr⟩ := hd
  have hpow : (16 : ℕ) ^ e = (2 ^ d) ^ r := calc
    (16 : ℕ) ^ e = (2 ^ 4) ^ e := rfl
    _ = 2 ^ (4 * e) := (pow_mul _ _ _).symm
    _ = 2 ^ (d * r) := by rw [hr]
    _ = (2 ^ d) ^ r := pow_mul _ _ _
  rw [hpow]
  apply satIterPower
  intro y
  simpa only [hc] using (FiniteField.pow_card y)
```
