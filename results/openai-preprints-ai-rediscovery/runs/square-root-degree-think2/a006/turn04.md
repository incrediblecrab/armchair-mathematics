```lean
namespace ThreeHeavyLift

def lin {ι : Type*} [Fintype ι] (u : ι → ℤ) (x : Cube ι) : ℤ :=
  ∑ i, if x i then u i else 0

abbrev row {ι : Type*} [Fintype ι] (a : ℤ) (u : ι → ℤ) (x : Cube ι) :=
  a + lin u x

abbrev band (p q : ℤ) : Prop :=
  (-2 ≤ p + q ∧ p + q ≤ 2) ∧ (-2 ≤ p - q ∧ p - q ≤ 2)

abbrev compatible (p q r : ℤ) : Prop := band p q ∧ band p r ∧ band q r

def digit (m : Fin 16) (k : ℕ) : ℤ := if m.val.testBit k then 1 else 0

def corner (p q r : ℤ) (m : Fin 16) (j : Fin 8) : ℤ :=
  let s := digit m 0
  let a := digit m 1
  let b := digit m 2
  let c := digit m 3
  if j.val = 0 then s else
  if j.val = 1 then a else
  if j.val = 2 then b else
  if j.val = 3 then p + a + b - s else
  if j.val = 4 then c else
  if j.val = 5 then q + a + c - s else
  if j.val = 6 then r + b + c - s else
  p + q + r + a + b + c - 2*s

abbrev valid (p q r : ℤ) (m : Fin 16) : Prop :=
  ∀ j : Fin 8, 0 ≤ corner p q r m j ∧ corner p q r m j ≤ 1

def completion (p q r : ℤ) : Option (Fin 16) :=
  (List.finRange 16).find? (fun m => decide (valid p q r m))

private theorem necessary {p q r : ℤ} {m : Fin 16} (h : valid p q r m) :
    compatible p q r := by
  have h0 := h (⟨0, by decide⟩ : Fin 8)
  have h1 := h (⟨1, by decide⟩ : Fin 8)
  have h2 := h (⟨2, by decide⟩ : Fin 8)
  have h3 := h (⟨3, by decide⟩ : Fin 8)
  have h4 := h (⟨4, by decide⟩ : Fin 8)
  have h5 := h (⟨5, by decide⟩ : Fin 8)
  have h6 := h (⟨6, by decide⟩ : Fin 8)
  have h7 := h (⟨7, by decide⟩ : Fin 8)
  norm_num [corner] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold compatible band
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem grid : ∀ i j k : Fin 5,
    let p := (i.val : ℤ) - 2
    let q := (j.val : ℤ) - 2
    let r := (k.val : ℤ) - 2
    compatible p q r → ∃ m : Fin 16, completion p q r = some m ∧ valid p q r m := by
  decide +kernel

private theorem sufficient {p q r : ℤ} (h : compatible p q r) :
    ∃ m : Fin 16, completion p q r = some m ∧ valid p q r m := by
  have bounds {a b : ℤ} (hb : band a b) :
      (-2 ≤ a ∧ a ≤ 2) ∧ (-2 ≤ b ∧ b ≤ 2) := by
    obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := hb
    omega
  have idx (a : ℤ) (ha : -2 ≤ a ∧ a ≤ 2) :
      ∃ i : Fin 5, (i.val : ℤ) - 2 = a := by
    refine ⟨⟨(a+2).toNat, by omega⟩, ?_⟩
    change ((a+2).toNat : ℤ) - 2 = a
    omega
  obtain ⟨i, hi⟩ := idx p (bounds h.1).1
  obtain ⟨j, hj⟩ := idx q (bounds h.1).2
  obtain ⟨k, hk⟩ := idx r (bounds h.2.1).2
  simpa only [hi, hj, hk] using
    (grid i j k (by simpa only [hi, hj, hk] using h))

private theorem radius {ι : Type*} [Fintype ι] (a : ℤ) (u : ι → ℤ)
    (h : ∀ x : Cube ι, -2 ≤ row a u x ∧ row a u x ≤ 2) :
    |2*a + (∑ i, u i)| + (∑ i, |u i|) ≤ 4 := by
  classical
  let x : Cube ι := fun i => decide (0 ≤ u i)
  let y : Cube ι := fun i => decide (u i < 0)
  have diff : lin u x - lin u y = ∑ i, |u i| := by
    unfold lin
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hp : 0 ≤ u i
    · simp [x, y, hp, not_lt.mpr hp, abs_of_nonneg hp]
    · have hn := lt_of_not_ge hp
      simp [x, y, hp, hn, abs_of_neg hn]
  have tot : lin u x + lin u y = ∑ i, u i := by
    unfold lin
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hp : 0 ≤ u i
    · simp [x, y, hp, not_lt.mpr hp]
    · simp [x, y, hp, lt_of_not_ge hp]
  have hx := (h x).2
  have hy := (h y).1
  change a + lin u x ≤ 2 at hx
  change -2 ≤ a + lin u y at hy
  have H : |2*a + (∑ i, u i)| ≤ 4 - (∑ i, |u i|) :=
    abs_le.mpr ⟨by omega, by omega⟩
  omega

private theorem plus_radius {ι : Type*} [Fintype ι] (a b : ℤ) (u v : ι → ℤ)
    (h : ∀ x, band (row a u x) (row b v x)) :
    |2*(a+b) + (∑ i, (u i + v i))| + (∑ i, |u i + v i|) ≤ 4 := by
  apply radius (a+b) (fun i => u i + v i)
  intro x
  have add : lin (fun i => u i + v i) x = lin u x + lin v x := by
    unfold lin
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> simp
  obtain ⟨lo, hi⟩ := (h x).1
  dsimp only [row] at lo hi ⊢
  rw [add]
  omega

private def cost (p q : ℤ) : ℤ := |p+q| + |p-q|

private theorem pair_cost {ι : Type*} [Fintype ι] (a b : ℤ) (u v : ι → ℤ)
    (h : ∀ x, band (row a u x) (row b v x)) :
    (∑ i, cost (u i) (v i)) ≤ 8 := by
  have hp := plus_radius a b u v h
  have hm := radius (a-b) (fun i => u i - v i) (by
    intro x
    have sub : lin (fun i => u i - v i) x = lin u x - lin v x := by
      unfold lin
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases x i <;> simp
    obtain ⟨lo, hi⟩ := (h x).2
    dsimp only [row] at lo hi ⊢
    rw [sub]
    omega)
  have := abs_nonneg (2*(a+b) + (∑ i, (u i + v i)))
  have := abs_nonneg (2*(a-b) + (∑ i, (u i - v i)))
  unfold cost
  rw [Finset.sum_add_distrib]
  omega

private theorem cost_bounds (a b : ℤ) :
    2*a ≤ cost a b ∧ -(2*a) ≤ cost a b ∧
    2*b ≤ cost a b ∧ -(2*b) ≤ cost a b := by
  have := le_abs_self (a+b)
  have := neg_le_abs (a+b)
  have := le_abs_self (a-b)
  have := neg_le_abs (a-b)
  unfold cost
  omega

private theorem charge (p q r : ℤ) (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) :
    4 ≤ cost p q + cost p r + cost q r := by
  have := cost_bounds p q
  have := cost_bounds p r
  have := cost_bounds q r
  omega

private theorem unit_of_tight (p q r : ℤ)
    (h : cost p q + cost p r + cost q r = 4) :
    |p| + |q| + |r| = 1 := by
  have := cost_bounds p q
  have := cost_bounds p r
  have := cost_bounds q r
  have hp : p = -1 ∨ p = 0 ∨ p = 1 := by omega
  have hq : q = -1 ∨ q = 0 ∨ q = 1 := by omega
  have hr : r = -1 ∨ r = 0 ∨ r = 1 := by omega
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl <;> revert h <;> decide

abbrev coords {ι : Type*} [Fintype ι] (u v w : ι → ℤ) :=
  Finset.univ.filter (fun i => u i ≠ 0 ∨ v i ≠ 0 ∨ w i ≠ 0)

private abbrev load (p q r : ℤ) := cost p q + cost p r + cost q r

private theorem total_load {ι : Type*} [Fintype ι] (a b c : ℤ) (u v w : ι → ℤ)
    (h : ∀ x, compatible (row a u x) (row b v x) (row c w x)) :
    (∑ i ∈ coords u v w, load (u i) (v i) (w i)) ≤ 24 := by
  classical
  have huv := pair_cost a b u v (fun x => (h x).1)
  have huw := pair_cost a c u w (fun x => (h x).2.1)
  have hvw := pair_cost b c v w (fun x => (h x).2.2)
  calc
    _ ≤ ∑ i, load (u i) (v i) (w i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
        intro i _ _
        dsimp [load, cost]
        positivity)
    _ ≤ 24 := by
      simp only [load, Finset.sum_add_distrib]
      omega

theorem affine_pair_lift {ι : Type*} [Fintype ι] (a b c : ℤ) (u v w : ι → ℤ) :
    (∀ x, compatible (row a u x) (row b v x) (row c w x)) ↔
      (coords u v w).card ≤ 6 ∧
      ∃ m : Cube ι → Fin 16, ∀ x,
        completion (row a u x) (row b v x) (row c w x) = some (m x) ∧
        valid (row a u x) (row b v x) (row c w x) (m x) := by
  classical
  constructor
  · intro h
    choose m hm using fun x => sufficient (h x)
    refine ⟨?_, m, hm⟩
    have cap : ((coords u v w).card : ℤ) * 4 ≤ 24 := calc
      _ = ∑ _i ∈ coords u v w, (4 : ℤ) := by simp
      _ ≤ ∑ i ∈ coords u v w, load (u i) (v i) (w i) :=
        Finset.sum_le_sum fun i hi => charge _ _ _ (Finset.mem_filter.mp hi).2
      _ ≤ 24 := total_load a b c u v w h
    omega
  · rintro ⟨_, m, hm⟩ x
    exact necessary (hm x).2

private theorem separate (p q : ℤ) (h : |p| + |q| ≤ 1) : p = 0 ∨ q = 0 := by
  by_contra! hn
  have := abs_pos.mpr hn.1
  have := abs_pos.mpr hn.2
  omega

private theorem pair_limits {ι : Type*} [Fintype ι] (a b : ℤ) (u v : ι → ℤ)
    (h : ∀ x, band (row a u x) (row b v x)) (disj : ∀ i, u i = 0 ∨ v i = 0) :
    ((∑ i, |u i|) + (∑ i, |v i|) ≤ 4) ∧
    ((∑ i, |u i|) + (∑ i, |v i|) = 4 →
      (2*a + ∑ i, u i) + (2*b + ∑ i, v i) = 0) := by
  have e (i : ι) : |u i + v i| = |u i| + |v i| := by
    rcases disj i with hi | hi <;> simp [hi]
  have H := plus_radius a b u v h
  simp only [e, Finset.sum_add_distrib] at H
  rw [show 2*(a+b) + ((∑ i, u i) + ∑ i, v i) =
      (2*a + ∑ i, u i) + (2*b + ∑ i, v i) by ring] at H
  have := abs_nonneg ((2*a + ∑ i, u i) + (2*b + ∑ i, v i))
  refine ⟨by omega, ?_⟩
  intro ht
  apply abs_eq_zero.mp
  omega

theorem six_active_shape {ι : Type*} [Fintype ι] (a b c : ℤ) (u v w : ι → ℤ)
    (h : ∀ x, compatible (row a u x) (row b v x) (row c w x))
    (six : (coords u v w).card = 6) :
    (∀ i, |u i| + |v i| + |w i| ≤ 1) ∧
    (∑ i, |u i|) = 2 ∧ (∑ i, |v i|) = 2 ∧ (∑ i, |w i|) = 2 ∧
    (2*a + ∑ i, u i) = 0 ∧ (2*b + ∑ i, v i) = 0 ∧ (2*c + ∑ i, w i) = 0 := by
  classical
  let s := coords u v w
  have hs : s.card = 6 := six
  have low (i : ι) (hi : i ∈ s) : (4 : ℤ) ≤ load (u i) (v i) (w i) :=
    charge _ _ _ (Finset.mem_filter.mp hi).2
  have cap : (∑ i ∈ s, load (u i) (v i) (w i)) ≤ 24 := total_load a b c u v w h
  have mass : (∑ _i ∈ s, (4 : ℤ)) = 24 := by simp [hs]
  have inside (i : ι) (hi : i ∈ s) : |u i| + |v i| + |w i| = 1 := by
    apply unit_of_tight
    change load (u i) (v i) (w i) = 4
    by_contra hn
    have H := Finset.sum_lt_sum low ⟨i, hi, lt_of_le_of_ne (low i hi) (Ne.symm hn)⟩
    omega
  have outside (i : ι) (hi : i ∉ s) : |u i| + |v i| + |w i| = 0 := by
    have H : ¬ (u i ≠ 0 ∨ v i ≠ 0 ∨ w i ≠ 0) := by
      intro H
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, H⟩)
    push_neg at H
    simp [H.1, H.2.1, H.2.2]
  have unit (i : ι) : |u i| + |v i| + |w i| ≤ 1 := by
    by_cases hi : i ∈ s
    · exact (inside i hi).le
    · rw [outside i hi]; decide
  have tot : (∑ i, |u i|) + (∑ i, |v i|) + (∑ i, |w i|) = 6 := calc
    _ = ∑ i, (|u i| + |v i| + |w i|) := by simp only [Finset.sum_add_distrib]
    _ = ∑ i ∈ s, (|u i| + |v i| + |w i|) := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => outside i hi)
    _ = ∑ _i ∈ s, (1 : ℤ) := Finset.sum_congr rfl inside
    _ = 6 := by simp [hs]
  have uv := pair_limits a b u v (fun x => (h x).1) (fun i =>
    separate _ _ (by have := unit i; have := abs_nonneg (w i); omega))
  have uw := pair_limits a c u w (fun x => (h x).2.1) (fun i =>
    separate _ _ (by have := unit i; have := abs_nonneg (v i); omega))
  have vw := pair_limits b c v w (fun x => (h x).2.2) (fun i =>
    separate _ _ (by have := unit i; have := abs_nonneg (u i); omega))
  obtain ⟨huv, zuv⟩ := uv
  obtain ⟨huw, zuw⟩ := uw
  obtain ⟨hvw, zvw⟩ := vw
  have h₁ := zuv (by omega)
  have h₂ := zuw (by omega)
  have h₃ := zvw (by omega)
  exact ⟨unit, by omega, by omega, by omega, by omega, by omega, by omega⟩

namespace Saturated

def count (n : ℕ) (v : Fin n → Bool) : ℕ :=
  ∑ i, if v i then 1 else 0

private theorem count_le (n : ℕ) (v : Fin n → Bool) : count n v ≤ n := calc
  _ ≤ ∑ _i : Fin n, (1 : ℕ) := by
    apply Finset.sum_le_sum
    intro i _
    split <;> decide
  _ = n := by simp

def layer (o x : Fin 64) (e : Fin 8) : Fin 10 :=
  let v (i : Fin 6) := x.val.testBit i.val != o.val.testBit i.val
  let w (i : Fin 3) := e.val.testBit i.val
  ⟨count 6 v + count 3 w, by have := count_le 6 v; have := count_le 3 w; omega⟩

def bit (x : Fin 64) (i : ℕ) : ℤ := if x.val.testBit i then 1 else 0

def pairRow (x : Fin 64) (k : ℕ) : ℤ := bit x (2*k) + bit x (2*k+1) - 1

def walk (k : Fin 10) : ℤ := 9 - 2*(k.val : ℤ)

def heavyWalk (j : Fin 8) : ℤ := 3 - 2*(count 3 (fun i => j.val.testBit i.val) : ℤ)

abbrev fits (x : Fin 64) (m : Fin 16) :=
  valid (pairRow x 0) (pairRow x 1) (pairRow x 2) m

def rawScore (p q r : ℤ) (k : Fin 10) (m : Fin 16) : ℤ :=
  ∑ j : Fin 8, (1 - 2*corner p q r m j) * (3*heavyWalk j + 2*walk k)

def rawEnvelope (p q r : ℤ) (k : Fin 10) : ℤ :=
  let t := p+q+r
  let z := walk k
  let n := |p| + |q| + |r|
  if n = 0 then max 3 (2*|z|)
  else if n = 1 then max (3+t*z) (-(t*z))
  else if n = 2 then (if t = 0 then 3 else 0)
  else p*q*r*z

def sliceScore (x : Fin 64) (k : Fin 10) (m : Fin 16) : ℤ :=
  rawScore (pairRow x 0) (pairRow x 1) (pairRow x 2) k m

def envelope (x : Fin 64) (k : Fin 10) : ℤ :=
  rawEnvelope (pairRow x 0) (pairRow x 1) (pairRow x 2) k

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem envelope_exact : ∀ (x : Fin 64) (k : Fin 10),
    (∀ m, fits x m → sliceScore x k m ≤ 8*envelope x k) ∧
    ∃ m, fits x m ∧ sliceScore x k m = 8*envelope x k := by
  decide +kernel

def envelopeSum (o : Fin 64) : ℤ := ∑ x : Fin 64, ∑ e : Fin 8, envelope x (layer o x e)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem orientation_check :
    (∀ o, envelopeSum o ≤ 1578) ∧ envelopeSum 21 = 1578 := by
  decide +kernel

def numerator (o : Fin 64) (m : Fin 64 → Fin 8 → Fin 16) : ℤ :=
  ∑ x : Fin 64, ∑ e : Fin 8, sliceScore x (layer o x e) (m x e)

theorem exact_saturated_max :
    (∀ o m, (∀ x e, fits x (m x e)) → numerator o m ≤ 12624) ∧
    ∃ m, (∀ x e, fits x (m x e)) ∧ numerator 21 m = 12624 := by
  have scale (o : Fin 64) :
      (∑ x : Fin 64, ∑ e : Fin 8, 8*envelope x (layer o x e)) = 8*envelopeSum o := by
    simp only [envelopeSum, Finset.mul_sum]
  constructor
  · intro o m hm
    calc
      numerator o m ≤ ∑ x : Fin 64, ∑ e : Fin 8, 8*envelope x (layer o x e) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e _ =>
          (envelope_exact x (layer o x e)).1 (m x e) (hm x e)
      _ = 8*envelopeSum o := scale o
      _ ≤ 12624 := by have := orientation_check.1 o; omega
  · choose m hm using fun (x : Fin 64) (e : Fin 8) => (envelope_exact x (layer 21 x e)).2
    refine ⟨m, fun x e => (hm x e).1, ?_⟩
    calc
      numerator 21 m = ∑ x : Fin 64, ∑ e : Fin 8, 8*envelope x (layer 21 x e) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => (hm x e).2
      _ = 8*envelopeSum 21 := scale 21
      _ = 12624 := by rw [orientation_check.2]; decide

def trit (i : Fin 3) : ℤ := (i.val : ℤ) - 1

def axis (d : Fin 6) (b : Bool) : Fin 3 :=
  match d.val with
  | 0 => if b then 1 else 0
  | 1 => if b then 2 else 0
  | 2 => if b then 0 else 1
  | 3 => if b then 2 else 1
  | 4 => if b then 0 else 2
  | _ => if b then 1 else 2

private theorem axis_complete : ∀ i j : Fin 3, i ≠ j →
    ∃ d : Fin 6, axis d false = i ∧ axis d true = j := by decide +kernel

private theorem axis_of_range (u : Bool → ℤ) (hu : u false ≠ u true)
    (hr : ∀ i, -1 ≤ u i ∧ u i ≤ 1) :
    ∃ d : Fin 6, ∀ i, trit (axis d i) = u i := by
  have pick (i : Bool) : ∃ t : Fin 3, trit t = u i := by
    have := hr i
    refine ⟨⟨(u i + 1).toNat, by omega⟩, ?_⟩
    change ((u i + 1).toNat : ℤ) - 1 = u i
    omega
  obtain ⟨i, hi⟩ := pick false
  obtain ⟨j, hj⟩ := pick true
  obtain ⟨d, h₀, h₁⟩ := axis_complete i j (by
    intro he
    exact hu (hi.symm.trans ((congrArg trit he).trans hj)))
  exact ⟨d, fun b => by cases b <;> simp only [h₀, h₁, hi, hj]⟩

private theorem axis_range {a b : ℤ} (h : band a b) (hb : b ≠ 0) :
    -1 ≤ a ∧ a ≤ 1 := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := h
  omega

private theorem band_swap {a b : ℤ} (h : band a b) : band b a := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := h
  unfold band
  omega

private theorem axes_of_compatible (p q r : Bool → ℤ)
    (hp : p false ≠ p true) (hq : q false ≠ q true) (hr : r false ≠ r true)
    (h : ∀ i j k, compatible (p i) (q j) (r k)) :
    ∃ a b c : Fin 6, (∀ i, trit (axis a i) = p i) ∧
      (∀ j, trit (axis b j) = q j) ∧ (∀ k, trit (axis c k) = r k) := by
  have nz (v : Bool → ℤ) (hv : v false ≠ v true) : ∃ i, v i ≠ 0 := by
    by_cases hz : v false = 0
    · exact ⟨true, fun ht => hv (hz.trans ht.symm)⟩
    · exact ⟨false, hz⟩
  obtain ⟨i, hi⟩ := nz p hp
  obtain ⟨j, hj⟩ := nz q hq
  obtain ⟨a, ha⟩ := axis_of_range p hp (fun t => axis_range (h t j false).1 hj)
  obtain ⟨b, hb⟩ := axis_of_range q hq (fun t => axis_range (band_swap (h i t false).1) hi)
  obtain ⟨c, hc⟩ := axis_of_range r hr (fun t => axis_range (band_swap (h i j t).2.1) hi)
  exact ⟨a, b, c, ha, hb, hc⟩

def vbit (v : Fin 8) (i : ℕ) : Bool := v.val.testBit i

private theorem vbit_onto : ∀ a b c : Bool, ∃ v : Fin 8,
    vbit v 0 = a ∧ vbit v 1 = b ∧ vbit v 2 = c := by decide +kernel

def shell6 (y : Fin 64) : Fin 7 :=
  let h (i : Fin 6) := y.val.testBit i.val
  ⟨count 6 h, by have := count_le 6 h; omega⟩

def jointLayer (t : Fin 7) (v : Fin 8) : Fin 10 :=
  let h (i : Fin 3) := vbit v i.val
  ⟨t.val + count 3 h, by have := count_le 3 h; have := t.isLt; omega⟩

private def cap6 (t : Fin 7) : ℤ :=
  match t.val with
  | 0 | 6 => 57
  | 1 | 5 => 45
  | 2 | 4 => 35
  | _ => 27

private abbrev entry (d : Fin 6) (v : Fin 8) (i : ℕ) := trit (axis d (vbit v i))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem raw_check : ∀ (i j l : Fin 3) (k : Fin 10) (m : Fin 16),
    valid (trit i) (trit j) (trit l) m →
    rawScore (trit i) (trit j) (trit l) k m ≤
      8 * rawEnvelope (trit i) (trit j) (trit l) k := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem face_check : ∀ (a b c : Fin 6) (t : Fin 7),
    (∑ v : Fin 8, rawEnvelope (entry a v 0) (entry b v 1) (entry c v 2)
      (jointLayer t v)) ≤ cap6 t := by decide +kernel

-- One private light direction for each of the three pair rows suffices.
-- Their endpoints may depend arbitrarily on the other six light bits.
-- The resulting gain is at most 17952/4096, strictly below sqrt 22.
theorem three_private_directions (p q r : Fin 64 → Bool → ℤ)
    (m : Fin 64 → Fin 8 → Fin 16)
    (hp : ∀ y, p y false ≠ p y true) (hq : ∀ y, q y false ≠ q y true)
    (hr : ∀ y, r y false ≠ r y true)
    (hm : ∀ y v, valid (p y (vbit v 0)) (q y (vbit v 1)) (r y (vbit v 2)) (m y v)) :
    (∑ y : Fin 64, ∑ v : Fin 8, rawScore (p y (vbit v 0)) (q y (vbit v 1))
      (r y (vbit v 2)) (jointLayer (shell6 y) v) (m y v)) ≤ 17952 := by
  have h (y : Fin 64) (i j k : Bool) : compatible (p y i) (q y j) (r y k) := by
    obtain ⟨v, h₀, h₁, h₂⟩ := vbit_onto i j k
    simpa only [h₀, h₁, h₂] using necessary (hm y v)
  have bound (y : Fin 64) :
      (∑ v : Fin 8, rawScore (p y (vbit v 0)) (q y (vbit v 1)) (r y (vbit v 2))
        (jointLayer (shell6 y) v) (m y v)) ≤ 8 * cap6 (shell6 y) := by
    obtain ⟨a, b, c, ha, hb, hc⟩ :=
      axes_of_compatible (p y) (q y) (r y) (hp y) (hq y) (hr y) (h y)
    calc
      _ ≤ ∑ v : Fin 8, 8 * rawEnvelope (entry a v 0) (entry b v 1) (entry c v 2)
            (jointLayer (shell6 y) v) := by
        apply Finset.sum_le_sum
        intro v _
        have hh : valid (entry a v 0) (entry b v 1) (entry c v 2) (m y v) := by
          simpa only [entry, ha, hb, hc] using hm y v
        have H := raw_check _ _ _ (jointLayer (shell6 y) v) (m y v) hh
        simpa only [entry, ha, hb, hc] using H
      _ = 8 * ∑ v : Fin 8, rawEnvelope (entry a v 0) (entry b v 1) (entry c v 2)
            (jointLayer (shell6 y) v) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (face_check a b c (shell6 y)) (by decide)
  calc
    _ ≤ ∑ y : Fin 64, 8 * cap6 (shell6 y) := Finset.sum_le_sum fun y _ => bound y
    _ = 17952 := by decide +kernel

end Saturated
end ThreeHeavyLift
```
