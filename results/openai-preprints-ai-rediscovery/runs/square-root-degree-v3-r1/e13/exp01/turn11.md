```lean
namespace StateTransfer

abbrev Transitions (σ : Type*) (n : ℕ) := Fin n → Bool → σ → σ

def run {σ : Type*} (start : σ) :
    (n : ℕ) → Transitions σ n → Cube (Fin n) → σ
  | 0, _, _ => start
  | n+1, L, x =>
      L 0 (x 0) (run start n (fun i => L i.succ) (fun i => x i.succ))

def transfer {σ : Type*} (start : σ) :
    (n : ℕ) → Transitions σ n → Cube (Fin n) → (σ → ℤ) → ℤ
  | 0, _, _, h => h start
  | n+1, L, s, h =>
      transfer start n (fun i => L i.succ) (fun i => s i.succ)
        (fun q => h (L 0 false q) + (if s 0 then -h (L 0 true q) else h (L 0 true q)))

def spin (b : Bool) : ℤ := if b then -1 else 1

def wal {ι : Type*} [Fintype ι] (s x : Cube ι) : ℤ :=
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

theorem transfer_eq {σ : Type*} (start : σ) (n : ℕ) (L : Transitions σ n)
    (s : Cube (Fin n)) (h : σ → ℤ) :
    transfer start n L s h = ∑ x, wal s x * h (run start n L x) := by
  induction n generalizing h with
  | zero => simp [transfer, run, wal, Cube]
  | succ n ih =>
    rw [transfer, ih, split_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    cases hs : s 0 <;> simp [wal_cons, run, hs, spin] <;> ring

private theorem wal_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (x : Cube ι) :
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
    @average α I g = @average α J g := by
  rw [Subsingleton.elim I J]

theorem coeff_in {ι : Type*} [Fintype ι] (I : Fintype (Cube ι))
    (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff f s = @average (Cube ι) I (fun x => f x * character s x) := by
  unfold fourierCoeff
  exact avg_change _ _ _

theorem coeff_transfer {σ : Type*} (start : σ) (n : ℕ) (L : Transitions σ n)
    (h : σ → ℤ) (s : Finset (Fin n)) :
    fourierCoeff (fun x => (h (run start n L x) : ℝ)) s =
      ((2 : ℝ)^n)⁻¹ * (transfer start n L (fun i => decide (i ∈ s)) h : ℝ) := by
  have hc : (Fintype.card (Cube (Fin n)) : ℝ) = 2^n := by
    simp [Cube, Fintype.card_pi]
  rw [coeff_in (inferInstance : Fintype (Cube (Fin n))), average, hc, transfer_eq,
    Int.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [Int.cast_mul, wal_mem]
  exact mul_comm _ _

theorem supported_iff {σ : Type*} (start : σ) (n : ℕ) (L : Transitions σ n)
    (h : σ → ℤ) (s : Finset (Fin n)) :
    fourierCoeff (fun x => (h (run start n L x) : ℝ)) s ≠ 0 ↔
      transfer start n L (fun i => decide (i ∈ s)) h ≠ 0 := by
  rw [coeff_transfer]
  simp

theorem uniform_transfer {σ : Type*} [Fintype σ] (n : ℕ)
    (E : Fin n → Bool → Equiv.Perm σ) (s : Cube (Fin n)) (h : σ → ℤ) :
    (∑ q, transfer q n (fun i b => E i b) s h) =
      (∏ i, if s i then (0 : ℤ) else 2) * ∑ q, h q := by
  induction n generalizing h with
  | zero => simp [transfer]
  | succ n ih =>
    let g (q : σ) := h (E 0 false q) + (if s 0 then -h (E 0 true q) else h (E 0 true q))
    have perm (b : Bool) : (∑ q, h (E 0 b q)) = ∑ q, h q :=
      Equiv.sum_comp (E 0 b) h
    have hg : (∑ q, g q) = (if s 0 then (0 : ℤ) else 2) * ∑ q, h q := by
      cases hs : s 0 <;> simp [g, hs, Finset.sum_add_distrib, perm] <;> ring
    change (∑ q, transfer q n (fun i b => E i.succ b) (fun i => s i.succ) g) = _
    rw [ih (fun i => E i.succ) (fun i => s i.succ) g, hg, Fin.prod_univ_succ]
    ring

theorem center_nonempty {σ : Type*} [Fintype σ] [DecidableEq σ]
    (start : σ) (m : ℤ) (n : ℕ) (E : Fin n → Bool → Equiv.Perm σ)
    (s : Cube (Fin n)) (h : σ → ℤ) (hne : ∃ i, s i = true) :
    (∑ q, ((if q = start then m else 0) - 1) * transfer q n (fun i b => E i b) s h) =
      m * transfer start n (fun i b => E i b) s h := by
  obtain ⟨i,hi⟩ := hne
  have hz : (∏ j, if s j then (0 : ℤ) else 2) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hu := uniform_transfer n E s h
  rw [hz, zero_mul] at hu
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul, hu]

theorem common_mask {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (s : Finset ι)
    (outside : ∀ i ∉ s, fourierCoeff f {i} = 0) (r : ι → ℝ) :
    (∑ i, fourierCoeff f {i} * r i)^2 ≤ ∑ i ∈ s, r i^2 := by
  let d : ℝ := Fintype.card (Cube ι)
  have hd : d ≠ 0 := by
    dsimp [d]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
  let w (_ : Cube ι) : ℝ := d⁻¹
  let b (y : Cube ι) (i : ι) := sign (y i)
  let t (i : ι) := if i ∈ s then r i else 0
  have hw : (∑ y, w y) = 1 := by simp [w, d, nsmul_eq_mul]
  have cover (x : Cube ι) : (∑ y, w y * CylinderCharge.density (b y) x) = 1 := by
    have bit (i : ι) : (∑ a : Bool, (1 + sign a * sign (x i))) = 2 := by
      cases h : x i <;> norm_num [sign, h]
    have expand :
        (∏ i, ∑ a : Bool, (1 + sign a * sign (x i))) =
        ∑ y : Cube ι, ∏ i, (1 + sign (y i) * sign (x i)) := by
      rw [Fintype.prod_sum]
    change (∑ y : Cube ι, d⁻¹ * ∏ i, (1 + sign (y i) * sign (x i))) = 1
    rw [← Finset.mul_sum, ← expand]
    simp only [bit, Finset.prod_const, Finset.card_univ]
    have hc : d = 2^Fintype.card ι := by simp [d, Cube, Fintype.card_pi]
    rw [← hc, inv_mul_cancel₀ hd]
  have budget : (∑ y, w y * (f y)^2) ≤ 1 := by
    have hh (y : Cube ι) : (f y)^2 = 1 := by
      rcases hf y with h | h <;> norm_num [h]
    simp only [hh, mul_one, hw, le_refl]
  have row (i : ι) : (∑ y, w y * (f y * b y i)) = fourierCoeff f {i} := by
    rw [coeff_in (inferInstance : Fintype (Cube ι)), average]
    simp [w, d, b, character, Finset.mul_sum]
  have energy (i : ι) : (∑ y, w y * b y i ^ 2) = 1 := by
    have hh (y : Cube ι) : b y i ^ 2 = 1 := by cases h : y i <;> norm_num [b, sign, h]
    simpa only [hh, mul_one] using hw
  have ht (i : ι) : fourierCoeff f {i} * t i = fourierCoeff f {i} * r i := by
    by_cases h : i ∈ s
    · simp [t, h]
    · simp [t, h, outside i h]
  have H := CylinderCharge.variance_charge w f b t 1 (by norm_num)
    (fun _ => by dsimp [w, d]; positivity) cover budget
  simp only [row, energy, one_mul, ht] at H
  refine H.trans_eq ?_
  calc
    (∑ i, t i ^ 2) = ∑ i ∈ s, t i ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro i _ hi
      simp [t, hi]
    _ = _ := Finset.sum_congr rfl (fun i hi => by simp [t, hi])

theorem sqrt_of_common_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (s : Finset ι)
    (hs : fourierCoeff f s ≠ 0) (outside : ∀ i ∉ s, fourierCoeff f {i} = 0) :
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  have hc : s.card ≤ fourierDegree f := by
    unfold fourierDegree
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
  have he : (singletonSum f)^2 ≤ (s.card : ℝ) := by
    simpa [singletonSum] using common_mask f hf s outside (fun _ => 1)
  calc
    singletonSum f ≤ |singletonSum f| := le_abs_self _
    _ = Real.sqrt ((singletonSum f)^2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (s.card : ℝ) := Real.sqrt_le_sqrt he
    _ ≤ _ := Real.sqrt_le_sqrt (by exact_mod_cast hc)

namespace Three

abbrev State := Fin 3
abbrev Row := State → ℤ
abbrev Layers (n : ℕ) := Fin n → Bool → Equiv.Perm State

def step (p q : State → State) (b : Bool) (r : Row) : Row := fun j =>
  r (p j) + if b then -r (q j) else r (q j)

def rows (v : Row) : (n : ℕ) → Layers n → Cube (Fin n) → Row
  | 0, _, _ => v
  | n+1, E, s => step (E 0 false).symm (E 0 true).symm (s 0)
      (rows v n (fun i => E i.succ) (fun i => s i.succ))

def dot (r h : Row) : ℤ := ∑ i, r i * h i

private theorem adj (p q : Equiv.Perm State) (b : Bool) (x h : Row) :
    dot (step p.symm q.symm b x) h =
      dot x (fun j => h (p j) + if b then -h (q j) else h (q j)) := by
  have re (e : Equiv.Perm State) :
      (∑ i, x (e.symm i) * h i) = ∑ i, x i * h (e i) := by
    simpa using Equiv.sum_comp e.symm (fun i => x i * h (e i))
  cases b <;> simp [dot, step, add_mul, mul_add, Finset.sum_add_distrib, re p, re q]

private theorem rows_dual (v : Row) (n : ℕ) (E : Layers n) (s : Cube (Fin n)) (h : Row) :
    dot (rows v n E s) h = ∑ q, v q * transfer q n (fun i b => E i b) s h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [rows, adj, ih, transfer]

def ray (a : State) (p : Bool) : Row := fun j =>
  if p then (if j = a then 0 else if j = a+1 then 1 else -1)
  else (if j = a then 2 else -1)

def scale (c : ℤ) (r : Row) : Row := fun j => c * r j

def factor (a : State) (p : Bool) (r : Row) : ℤ :=
  r (a+1) * ray a p (a+1)

def Matches (a : State) (p : Bool) (r : Row) : Prop :=
  factor a p r ≠ 0 ∧ ∀ j, r j = factor a p r * ray a p j

def Triple (x y z : Row) : Prop :=
  ∃ (a : State) (u v : Bool),
    Matches a u x ∧ Matches a v y ∧ Matches a (Bool.xor u v) z

private def act (k : State) (e : Bool) (i : State) : State :=
  if e then k-i else k+i

private theorem encode (p : Equiv.Perm State) :
    ∃ (k : State) (e : Bool), (p : State → State) = act k e := by
  have tab : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
      ∃ e : Bool, x = act x e 0 ∧ y = act x e 1 ∧ z = act x e 2 := by
    decide +kernel
  obtain ⟨e,h0,h1,h2⟩ := tab (p 0) (p 1) (p 2)
    (fun hh => (show (0 : State) ≠ 1 by decide) (p.injective hh))
    (fun hh => (show (0 : State) ≠ 2 by decide) (p.injective hh))
    (fun hh => (show (1 : State) ≠ 2 by decide) (p.injective hh))
  refine ⟨p 0, e, ?_⟩
  funext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem table_codes (k : Fin 3) (e : Bool) (l : Fin 3) (d : Bool) :
    ∀ (a : Fin 3) (u v b c : Bool),
      (∃ i : Fin 3, step (act k e) (act l d) b (ray a u) i ≠ 0) →
      (∃ i : Fin 3, step (act k e) (act l d) c (ray a v) i ≠ 0) →
      Triple (step (act k e) (act l d) b (ray a u))
        (step (act k e) (act l d) c (ray a v))
        (step (act k e) (act l d) (Bool.xor b c) (ray a (Bool.xor u v))) := by
  unfold Triple Matches
  fin_cases k <;> cases e <;> fin_cases l <;> cases d <;> decide +kernel

private theorem table (p q : Equiv.Perm State) :
    ∀ (a : State) (u v b c : Bool),
      (∃ i : State, step p q b (ray a u) i ≠ 0) →
      (∃ i : State, step p q c (ray a v) i ≠ 0) →
      Triple (step p q b (ray a u)) (step p q c (ray a v))
        (step p q (Bool.xor b c) (ray a (Bool.xor u v))) := by
  obtain ⟨k,e,hp⟩ := encode p
  obtain ⟨l,d,hq⟩ := encode q
  rw [hp,hq]
  exact table_codes k e l d

private theorem scale_match {a : State} {p : Bool} {v : Row} {c : ℤ}
    (h : Matches a p v) (hc : c ≠ 0) : Matches a p (scale c v) := by
  have he : factor a p (scale c v) = c * factor a p v := by
    simp only [scale, factor, mul_assoc]
  refine ⟨by rw [he]; exact mul_ne_zero hc h.1, ?_⟩
  intro j
  change c * v j = factor a p (scale c v) * ray a p j
  rw [he, h.2 j, mul_assoc]

private theorem step_scale (p q : State → State) (b : Bool) (c : ℤ) (v : Row) :
    step p q b (scale c v) = scale c (step p q b v) := by
  funext j
  cases b <;> simp [step, scale] <;> ring

private theorem live {p q : State → State} {b : Bool} {c : ℤ} {v : Row}
    (h : step p q b (scale c v) ≠ 0) : ∃ i, step p q b v i ≠ 0 := by
  by_contra! h0
  apply h
  rw [step_scale]
  funext j
  simp [scale, h0]

private theorem advance (p q : Equiv.Perm State) {b c : Bool} {x y z : Row}
    (h : Triple x y z) (hnx : step p q b x ≠ 0) (hny : step p q c y ≠ 0) :
    Triple (step p q b x) (step p q c y) (step p q (Bool.xor b c) z) := by
  obtain ⟨a,u,v,hx,hy,hz⟩ := h
  have ex : x = scale (factor a u x) (ray a u) := funext hx.2
  have ey : y = scale (factor a v y) (ray a v) := funext hy.2
  have ez : z = scale (factor a (Bool.xor u v) z) (ray a (Bool.xor u v)) :=
    funext hz.2
  rw [ex] at hnx
  rw [ey] at hny
  obtain ⟨a',u',v',h₁,h₂,h₃⟩ := table p q a u v b c (live hnx) (live hny)
  refine ⟨a',u',v',?_,?_,?_⟩
  · rw [ex, step_scale]
    exact scale_match h₁ hx.1
  · rw [ey, step_scale]
    exact scale_match h₂ hy.1
  · rw [ez, step_scale]
    exact scale_match h₃ hz.1

private theorem initial : ∀ a : State,
    Triple (ray a false) (ray a false) (ray a false) := by
  unfold Triple Matches
  decide +kernel

theorem row_flag (a : State) (n : ℕ) (E : Layers n) (s t : Cube (Fin n)) :
    rows (ray a false) n E s ≠ 0 → rows (ray a false) n E t ≠ 0 →
    Triple (rows (ray a false) n E s) (rows (ray a false) n E t)
      (rows (ray a false) n E (fun i => Bool.xor (s i) (t i))) := by
  induction n with
  | zero => exact fun _ _ => initial a
  | succ n ih =>
    intro hs ht
    have back (u : Cube (Fin (n+1))) (hu : rows (ray a false) (n+1) E u ≠ 0) :
        rows (ray a false) n (fun i => E i.succ) (fun i => u i.succ) ≠ 0 := by
      intro he
      apply hu
      funext j
      simp [rows, he, step]
    exact advance (E 0 false).symm (E 0 true).symm
      (b := s 0) (c := t 0) (ih _ _ _ (back s hs) (back t ht)) hs ht

def readSign (h : State → Bool) (v : Row) : ℤ := dot v (fun i => spin (h i))

private theorem read_match {a : State} {p : Bool} {v : Row}
    (h : State → Bool) (hm : Matches a p v) :
    readSign h v = factor a p v * readSign h (ray a p) := by
  unfold readSign dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hm.2 i]
  ring

private theorem terminal_table :
    ∀ (a : State) (u v : Bool) (h : State → Bool),
      readSign h (ray a u) ≠ 0 → readSign h (ray a v) ≠ 0 →
      readSign h (ray a (Bool.xor u v)) ≠ 0 := by decide +kernel

theorem centered_xor (a : State) (n : ℕ) (E : Layers n) (h : State → Bool)
    (s t : Cube (Fin n)) (hs : readSign h (rows (ray a false) n E s) ≠ 0)
    (ht : readSign h (rows (ray a false) n E t) ≠ 0) :
    readSign h (rows (ray a false) n E (fun i => Bool.xor (s i) (t i))) ≠ 0 := by
  have nz (r : Row) (hr : readSign h r ≠ 0) : r ≠ 0 := by
    rintro rfl
    exact hr (by simp [readSign, dot])
  obtain ⟨a',u,v,hu,hv,hw⟩ := row_flag a n E s t (nz _ hs) (nz _ ht)
  rw [read_match h hu] at hs
  rw [read_match h hv] at ht
  rw [read_match h hw]
  exact mul_ne_zero hw.1 (terminal_table a' u v h
    (right_ne_zero_of_mul hs) (right_ne_zero_of_mul ht))

def gate (a : State) (n : ℕ) (E : Layers n) (h : State → Bool) :
    Cube (Fin n) → ℝ := fun x => (spin (h (run a n (fun i b => E i b) x)) : ℝ)

theorem centered_iff (a : State) (n : ℕ) (E : Layers n) (h : State → Bool)
    (s : Finset (Fin n)) (hne : s.Nonempty) :
    fourierCoeff (gate a n E h) s ≠ 0 ↔
      readSign h (rows (ray a false) n E (fun i => decide (i ∈ s))) ≠ 0 := by
  obtain ⟨i,hi⟩ := hne
  let mask (j : Fin n) := decide (j ∈ s)
  let H (q : State) := spin (h q)
  have hr (q : State) : ray a false q = (if q = a then 3 else 0) - 1 := by
    by_cases he : q = a <;> simp [ray, he]
  have he : readSign h (rows (ray a false) n E mask) =
      3 * transfer a n (fun j b => E j b) mask H := by
    change dot (rows (ray a false) n E mask) H = _
    rw [rows_dual]
    simp only [hr]
    exact center_nonempty a 3 n E mask H ⟨i, by simp [mask, hi]⟩
  change fourierCoeff (fun x => (H (run a n (fun j b => E j b) x) : ℝ)) s ≠ 0 ↔
    readSign h (rows (ray a false) n E mask) ≠ 0
  rw [supported_iff, he]
  simp [mask]

theorem supported_active_subset (a : State) (n : ℕ) (E : Layers n) (h : State → Bool)
    (s : Finset (Fin n)) (hne : s.Nonempty)
    (hs : ∀ i ∈ s, fourierCoeff (gate a n E h) {i} ≠ 0) :
    fourierCoeff (gate a n E h) s ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert j s hj ih =>
    have H := hs j (Finset.mem_insert_self j s)
    by_cases he : s.Nonempty
    · have J := ih he (fun i hi => hs i (Finset.mem_insert_of_mem hi))
      have K := centered_xor a n E h _ _
        ((centered_iff a n E h {j} (Finset.singleton_nonempty j)).mp H)
        ((centered_iff a n E h s he).mp J)
      have eq : (fun i => Bool.xor (decide (i ∈ ({j} : Finset (Fin n)))) (decide (i ∈ s))) =
          (fun i => decide (i ∈ insert j s)) := by
        funext i
        by_cases hij : i = j
        · subst i
          simp [hj]
        · simp [hij]
      exact (centered_iff a n E h _ hne).mpr (eq ▸ K)
    · have h0 := Finset.not_nonempty_iff_eq_empty.mp he
      subst s
      simpa using H

theorem singletonSum_perm_three (a : State) (n : ℕ) (E : Layers n) (h : State → Bool) :
    singletonSum (gate a n E h) ≤ Real.sqrt (fourierDegree (gate a n E h)) := by
  classical
  let f := gate a n E h
  let s := Finset.univ.filter fun i : Fin n => fourierCoeff f {i} ≠ 0
  have outside (i : Fin n) (hi : i ∉ s) : fourierCoeff f {i} = 0 := by
    simpa [s] using hi
  by_cases hn : s.Nonempty
  · have hs := supported_active_subset a n E h s hn
      (fun i hi => (Finset.mem_filter.mp hi).2)
    apply sqrt_of_common_support f _ s hs outside
    intro x
    cases hh : h (run a n (fun j b => E j b) x) <;> simp [f, gate, spin, hh]
  · have h0 := Finset.not_nonempty_iff_eq_empty.mp hn
    have zero (i : Fin n) : fourierCoeff f {i} = 0 := outside i (by simp [h0])
    change singletonSum f ≤ _
    simpa [singletonSum, zero] using Real.sqrt_nonneg (fourierDegree f : ℝ)

end Three
end StateTransfer
```
