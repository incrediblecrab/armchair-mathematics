```lean
namespace TwoStateFlag

abbrev Layers (n : ℕ) := Fin n → Bool → Bool → Bool

def run (a : Bool) : (n : ℕ) → Layers n → Cube (Fin n) → Bool
  | 0, _, _ => a
  | n+1, L, x => L 0 (x 0) (run a n (fun i => L i.succ) (fun i => x i.succ))

def transfer (a : Bool) : (n : ℕ) → Layers n → Cube (Fin n) → (Bool → ℤ) → ℤ
  | 0, _, _, h => h a
  | n+1, L, s, h =>
      transfer a n (fun i => L i.succ) (fun i => s i.succ)
        (fun q => h (L 0 false q) + (if s 0 then -h (L 0 true q) else h (L 0 true q)))

def spin (b : Bool) : ℤ := if b then -1 else 1

def wal {n : ℕ} (s x : Cube (Fin n)) : ℤ :=
  ∏ i, if s i then spin (x i) else 1

private def splitCube (n : ℕ) : Bool × Cube (Fin n) ≃ Cube (Fin (n+1)) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv := by rintro ⟨b,x⟩; rfl
  right_inv := by
    intro x
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> rfl

private theorem split_sum (n : ℕ) (g : Cube (Fin (n+1)) → ℤ) :
    (∑ x, g x) = (∑ y, g (Fin.cons false y)) + ∑ y, g (Fin.cons true y) := by
  calc
    _ = ∑ p : Bool × Cube (Fin n), g (Fin.cons p.1 p.2) :=
      ((splitCube n).sum_comp g).symm
    _ = _ := by simp [Fintype.sum_prod_type, add_comm]

private theorem wal_cons {n : ℕ} (s : Cube (Fin (n+1))) (b : Bool) (y : Cube (Fin n)) :
    wal s (Fin.cons b y) =
      (if s 0 then spin b else 1) * wal (fun i => s i.succ) y := by
  simp [wal, Fin.prod_univ_succ]

theorem transfer_eq (a : Bool) (n : ℕ) (L : Layers n) (s : Cube (Fin n)) (h : Bool → ℤ) :
    transfer a n L s h = ∑ x, wal s x * h (run a n L x) := by
  induction n generalizing h with
  | zero => simp [transfer, run, wal, Cube]
  | succ n ih =>
    rw [transfer, ih, split_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    cases hs : s 0 <;> simp [wal_cons, run, hs, spin] <;> ring

private theorem wal_mem {n : ℕ} (s : Finset (Fin n)) (x : Cube (Fin n)) :
    (wal (fun i => decide (i ∈ s)) x : ℝ) = character s x := by
  have hp : wal (fun i => decide (i ∈ s)) x = ∏ i ∈ s, spin (x i) := by
    unfold wal
    calc
      _ = ∏ i ∈ s, (if decide (i ∈ s) then spin (x i) else 1) := by
        symm
        apply Finset.prod_subset (Finset.subset_univ s)
        intro i _ hi
        simp [hi]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [hi]
  rw [hp, Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases hx : x i <;> norm_num [spin, sign, hx]

private theorem avg_change {α : Type*} (I J : Fintype α) (g : α → ℝ) :
    @average α I g = @average α J g := by rw [Subsingleton.elim I J]

private theorem coeff_in {ι : Type*} [Fintype ι] (I : Fintype (Cube ι))
    (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff f s = @average (Cube ι) I (fun x => f x * character s x) := by
  unfold fourierCoeff
  exact avg_change _ _ _

def gate (a : Bool) (n : ℕ) (L : Layers n) : Cube (Fin n) → ℝ :=
  fun x => (spin (run a n L x) : ℝ)

theorem supported_iff (a : Bool) (n : ℕ) (L : Layers n) (s : Finset (Fin n)) :
    fourierCoeff (gate a n L) s ≠ 0 ↔
      transfer a n L (fun i => decide (i ∈ s)) spin ≠ 0 := by
  have hc : (Fintype.card (Cube (Fin n)) : ℝ) = 2^n := by
    simp [Cube, Fintype.card_pi]
  have he : fourierCoeff (gate a n L) s = ((2 : ℝ)^n)⁻¹ *
      (transfer a n L (fun i => decide (i ∈ s)) spin : ℝ) := by
    rw [coeff_in (inferInstance : Fintype (Cube (Fin n))), average, hc, transfer_eq,
      Int.cast_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [Int.cast_mul, wal_mem]
    exact mul_comm _ _
  rw [he]
  simp

private theorem zero_wal {n : ℕ} (s : Cube (Fin n)) (hne : ∃ i, s i = true) :
    ∑ x, wal s x = 0 := by
  obtain ⟨i,hi⟩ := hne
  calc
    _ = ∏ j, ∑ b : Bool, (if s j then spin b else 1 : ℤ) := by
      rw [Fintype.prod_sum]
      rfl
    _ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by norm_num [hi, spin])

-- On every nonempty mask there is just one possible contrast on the two states.
private theorem contrast (a : Bool) (n : ℕ) (L : Layers n) (s : Cube (Fin n))
    (h : Bool → ℤ) (hne : ∃ i, s i = true) :
    2 * transfer a n L s h = (h false - h true) * transfer a n L s spin := by
  have point (q : Bool) :
      2*h q = (h false-h true)*spin q + (h false+h true) := by
    cases q <;> simp [spin] <;> ring
  calc
    _ = ∑ x, ((h false - h true) * (wal s x * spin (run a n L x)) +
              (h false + h true) * wal s x) := by
      rw [transfer_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [show 2 * (wal s x * h (run a n L x)) =
          wal s x * (2*h (run a n L x)) by ring, point]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        zero_wal s hne, mul_zero, add_zero, transfer_eq]

private def col (T : Bool → Bool → Bool) (b q : Bool) : ℤ :=
  spin (T false q) + if b then -spin (T true q) else spin (T true q)

private def delta (T : Bool → Bool → Bool) (b : Bool) : ℤ :=
  col T b false - col T b true

private def pick (T : Bool → Bool → Bool) : Bool := decide (delta T true ≠ 0)

private def mk (a b c d : Bool) : Bool → Bool → Bool
  | false, false => a
  | false, true => b
  | true, false => c
  | true, true => d

private theorem rules (T : Bool → Bool → Bool) (u q : Bool) (hu : delta T u ≠ 0) :
    delta T (pick T) ≠ 0 ∧ (pick T = false → col T true q = 0) := by
  have tab : ∀ a b c d u q : Bool, delta (mk a b c d) u ≠ 0 →
      delta (mk a b c d) (pick (mk a b c d)) ≠ 0 ∧
        (pick (mk a b c d) = false → col (mk a b c d) true q = 0) := by decide +kernel
  have eq : mk (T false false) (T false true) (T true false) (T true true) = T := by
    funext i j
    cases i <;> cases j <;> rfl
  have hh := tab (T false false) (T false true) (T true false) (T true true) u q
  rw [eq] at hh
  exact hh hu

def Contains {n : ℕ} (m t : Cube (Fin n)) : Prop := ∀ i, t i = true → m i = true

-- Not merely a mask covering the singleton support: the Fourier support
-- has a greatest element, for arbitrary sequences of merging binary maps.
theorem principal (a : Bool) (n : ℕ) (L : Layers n)
    (live : ∃ t : Cube (Fin n), transfer a n L t spin ≠ 0) :
    ∃ m : Cube (Fin n), transfer a n L m spin ≠ 0 ∧
      ∀ t, transfer a n L t spin ≠ 0 → Contains m t := by
  induction n with
  | zero =>
    obtain ⟨m,hm⟩ := live
    exact ⟨m, hm, fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    let P : Layers n := fun i => L i.succ
    let T := L 0
    let old := fun s : Cube (Fin n) => transfer a n P s spin
    let new := fun s : Cube (Fin (n+1)) => transfer a (n+1) L s spin
    change ∃ t, new t ≠ 0 at live
    change ∃ m, new m ≠ 0 ∧ ∀ t, new t ≠ 0 → Contains m t
    have link (s : Cube (Fin (n+1))) (hne : ∃ i : Fin n, s i.succ = true) :
        new s ≠ 0 ↔ delta T (s 0) ≠ 0 ∧ old (fun i => s i.succ) ≠ 0 := by
      have he : 2 * new s = delta T (s 0) * old (fun i => s i.succ) :=
        contrast a n P _ (col T (s 0)) hne
      constructor
      · intro hh
        have hn := mul_ne_zero (show (2 : ℤ) ≠ 0 by decide) hh
        rw [he] at hn
        exact ⟨left_ne_zero_of_mul hn, right_ne_zero_of_mul hn⟩
      · rintro ⟨hd,ho⟩ hz
        rw [hz,mul_zero] at he
        exact mul_ne_zero hd ho he.symm
    by_cases deep : ∃ t : Cube (Fin (n+1)), new t ≠ 0 ∧ ∃ i : Fin n, t i.succ = true
    · obtain ⟨t,ht,i,hi⟩ := deep
      obtain ⟨hd,ho⟩ := (link t ⟨i,hi⟩).mp ht
      obtain ⟨m,hm,cover⟩ := ih P ⟨_,ho⟩
      have hmne : m i = true := cover _ ho i hi
      let z := Fin.cons (pick T) m
      have nz : new z ≠ 0 :=
        (link z ⟨i,hmne⟩).mpr ⟨(rules T (t 0) false hd).1,hm⟩
      refine ⟨z,nz,?_⟩
      intro s hs j
      refine Fin.cases ?_ (fun k => ?_) j
      · intro hj
        change pick T = true
        cases hh : pick T with
        | true => rfl
        | false =>
          exfalso
          apply hs
          change transfer a n P (fun k => s k.succ) (col T (s 0)) = 0
          have hz : col T (s 0) = fun _ => 0 := by
            funext q
            rw [hj]
            exact (rules T (t 0) q hd).2 hh
          rw [hz, transfer_eq]
          simp
      · intro hj
        exact cover _ ((link s ⟨k,hj⟩).mp hs).2 k hj
    · have chooseHead (m : Cube (Fin (n+1))) (hm : new m ≠ 0)
          (cover : ∀ t, new t ≠ 0 → t 0 = true → m 0 = true) :
          ∃ z, new z ≠ 0 ∧ ∀ t, new t ≠ 0 → Contains z t := by
        refine ⟨m,hm,?_⟩
        intro s hs j
        refine Fin.cases (cover s hs) (fun i hi => ?_) j
        exact (deep ⟨s,hs,i,hi⟩).elim
      by_cases existsHead : ∃ t : Cube (Fin (n+1)), new t ≠ 0 ∧ t 0 = true
      · obtain ⟨m,hm,h0⟩ := existsHead
        exact chooseHead m hm (fun _ _ _ => h0)
      · obtain ⟨m,hm⟩ := live
        exact chooseHead m hm (fun s hs h0 => (existsHead ⟨s,hs,h0⟩).elim)

theorem greatest_support (a : Bool) (n : ℕ) (L : Layers n) (s₀ : Finset (Fin n))
    (h₀ : fourierCoeff (gate a n L) s₀ ≠ 0) :
    ∃ m : Finset (Fin n), fourierCoeff (gate a n L) m ≠ 0 ∧
      ∀ t, fourierCoeff (gate a n L) t ≠ 0 → t ⊆ m := by
  obtain ⟨u,hu,cover⟩ := principal a n L ⟨_, (supported_iff a n L s₀).mp h₀⟩
  let m := Finset.univ.filter (fun i : Fin n => u i = true)
  have he : (fun i => decide (i ∈ m)) = u := by
    funext i
    cases hi : u i <;> simp [m,hi]
  refine ⟨m,(supported_iff a n L m).mpr (he ▸ hu),?_⟩
  intro t ht i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,cover _ ((supported_iff a n L t).mp ht)
    i (by simp [hi])⟩

end TwoStateFlag
```
