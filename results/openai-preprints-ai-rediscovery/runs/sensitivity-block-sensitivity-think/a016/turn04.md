```lean
namespace TenSheets

def Cube : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Cube n

def side {n : ℕ} {α : Type} (f : Cube (n + 1) → α) (b : Bool)
    (x : Cube n) : α := f (b, x)

def total : (n : ℕ) → (Cube n → ℤ) → ℤ
  | 0, f => f ()
  | n + 1, f => total n (side f false) + total n (side f true)

def bit (b : Bool) : ℤ := if b then 1 else 0

def gap (a b : Bool) : ℤ := if a = b then 0 else 1

def degree : (n : ℕ) → (Cube n → Bool) → Cube n → ℤ
  | 0, _, _ => 0
  | n + 1, f, x =>
    degree n (side f x.1) x.2 + gap (f x) (f (!x.1, x.2))

private def mass (n : ℕ) (f : Cube n → Bool) : ℤ :=
  total n fun x => bit (f x)

private def edges : (n : ℕ) → (Cube n → Bool) → ℤ
  | 0, _ => 0
  | n + 1, f =>
    edges n (side f false) + edges n (side f true) +
      total n (fun x => gap (side f false x) (side f true x))

private theorem total_const (n : ℕ) (a : ℤ) :
    total n (fun _ => a) = 2^n * a := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total n (fun _ => a) + total n (fun _ => a) = _
    rw [ih, pow_succ]
    ring

private theorem total_add (n : ℕ) (f g : Cube n → ℤ) :
    total n (fun x => f x + g x) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun x => side f false x + side g false x) +
      total n (fun x => side f true x + side g true x) =
      (total n (side f false) + total n (side f true)) +
      (total n (side g false) + total n (side g true))
    rw [ih, ih]
    ring

private theorem total_mul (a : ℤ) (n : ℕ) (f : Cube n → ℤ) :
    total n (fun x => a * f x) = a * total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun x => a * side f false x) +
      total n (fun x => a * side f true x) = _
    rw [ih, ih]
    exact (mul_add _ _ _).symm

private theorem total_mono (n : ℕ) (f g : Cube n → ℤ) (h : ∀ x, f x ≤ g x) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    exact add_le_add
      (ih (side f false) (side g false) fun x => h (false, x))
      (ih (side f true) (side g true) fun x => h (true, x))

private theorem total_sum {J : Type} [Fintype J] (n : ℕ) (f : J → Cube n → ℤ) :
    total n (fun x => ∑ j, f j x) = ∑ j, total n (f j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun x => ∑ j, side (f j) false x) +
      total n (fun x => ∑ j, side (f j) true x) =
      ∑ j, (total n (side (f j) false) + total n (side (f j) true))
    rw [ih (fun j => side (f j) false), ih (fun j => side (f j) true),
      Finset.sum_add_distrib]

private theorem mass_bounds (n : ℕ) (f : Cube n → Bool) :
    0 ≤ mass n f ∧ mass n f ≤ 2^n := by
  constructor
  · have h := total_mono n (fun _ => 0) (fun x => bit (f x))
      (fun x => by cases f x <;> decide)
    simpa only [mass, total_const, mul_zero] using h
  · have h := total_mono n (fun x => bit (f x)) (fun _ => 1)
      (fun x => by cases f x <;> decide)
    simpa only [mass, total_const, mul_one] using h

private theorem mass_pos (n : ℕ) (f : Cube n → Bool) (h : ∃ x, f x = true) :
    0 < mass n f := by
  induction n with
  | zero =>
    obtain ⟨⟨⟩, hx⟩ := h
    change 0 < bit (f ())
    rw [hx]
    decide
  | succ n ih =>
    obtain ⟨⟨b, x⟩, hx⟩ := h
    change 0 < mass n (side f false) + mass n (side f true)
    cases b with
    | false => exact add_pos_of_pos_of_nonneg (ih _ ⟨x, hx⟩) (mass_bounds n _).1
    | true => exact add_pos_of_nonneg_of_pos (mass_bounds n _).1 (ih _ ⟨x, hx⟩)

private theorem edge_account (a b : ℤ) (n : ℕ) (f : Cube n → Bool) :
    total n (fun x => (if f x then a else b) * degree n f x) =
      (a + b) * edges n f := by
  induction n with
  | zero => simp [total, degree, edges]
  | succ n ih =>
    let l := side f false
    let r := side f true
    let c (z : Bool) := if z then a else b
    have cross :
        total n (fun x => c (l x) * gap (l x) (r x)) +
        total n (fun x => c (r x) * gap (r x) (l x)) =
        (a + b) * total n (fun x => gap (l x) (r x)) := by
      rw [← total_add, ← total_mul]
      apply congrArg (total n)
      funext x
      cases hl : l x <;> cases hr : r x <;> simp [c, gap, add_comm]
    change total n (fun x => c (l x) * (degree n l x + gap (l x) (r x))) +
      total n (fun x => c (r x) * (degree n r x + gap (r x) (l x))) =
      (a + b) * (edges n l + edges n r + total n (fun x => gap (l x) (r x)))
    simp only [mul_add, total_add]
    have L : total n (fun x => c (l x) * degree n l x) = (a+b)*edges n l := ih l
    have R : total n (fun x => c (r x) * degree n r x) = (a+b)*edges n r := ih r
    rw [L, R]
    linear_combination cross

private def Shape (v w e : ℤ) : Prop :=
  12*w ≤ 4*e ∨ 4*w+v ≤ 4*e ∨ 2*v ≤ 4*e ∨
  4*(v-w)+v ≤ 4*e ∨ 12*(v-w) ≤ 4*e

set_option maxHeartbeats 2000000 in
private theorem edge_shape (n : ℕ) (f : Cube n → Bool) :
    Shape (2^n) (mass n f) (edges n f) := by
  induction n with
  | zero =>
    cases h : f () <;> simp [Shape, mass, edges, total, bit, h]
  | succ n ih =>
    let l := side f false
    let r := side f true
    let d := total n fun x => gap (l x) (r x)
    have lr : mass n l ≤ mass n r + d := by
      change total n (fun x => bit (l x)) ≤
        total n (fun x => bit (r x)) + total n (fun x => gap (l x) (r x))
      rw [← total_add]
      apply total_mono
      intro x
      cases l x <;> cases r x <;> decide
    have rl : mass n r ≤ mass n l + d := by
      change total n (fun x => bit (r x)) ≤
        total n (fun x => bit (l x)) + total n (fun x => gap (l x) (r x))
      rw [← total_add]
      apply total_mono
      intro x
      cases l x <;> cases r x <;> decide
    have L := ih l
    have R := ih r
    obtain ⟨l₀, l₁⟩ := mass_bounds n l
    obtain ⟨r₀, r₁⟩ := mass_bounds n r
    change Shape (2^(n+1)) (mass n l + mass n r) (edges n l + edges n r + d)
    rw [pow_succ]
    unfold Shape at L R ⊢
    rcases L with L|L|L|L|L <;> rcases R with R|R|R|R|R <;> omega

private theorem sheet_price (n : ℕ) (f : Cube n → Bool) (hne : ∃ x, f x = true)
    (cap : ∀ x, f x = true → degree n f x ≤ 2) :
    (2:ℤ)^n ≤ 4*mass n f ∧
    2*2^n ≤ total n (degree n f) + 4*mass n f := by
  have H := total_mono n
    (fun x => (if f x then (1:ℤ) else 0) * degree n f x)
    (fun x => 2 * bit (f x)) (by
      intro x
      cases h : f x with
      | false => simp [bit]
      | true => simpa [h, bit] using cap x h)
  rw [edge_account, total_mul] at H
  change ((1:ℤ)+0)*edges n f ≤ 2*mass n f at H
  have two : (1:ℤ) + 1 = 2 := by decide
  have E : total n (degree n f) = 2 * edges n f := by
    simpa only [ite_self, one_mul, two] using edge_account 1 1 n f
  rw [E]
  have S := edge_shape n f
  have pos := mass_pos n f hne
  have hi := (mass_bounds n f).2
  unfold Shape at S
  rcases S with S|S|S|S|S <;> constructor <;> omega

theorem ten_sheet_overload (n : ℕ) (f : Fin 10 → Cube n → Bool)
    (nonempty : ∀ j, ∃ x, f j x = true)
    (inside : ∀ j x, f j x = true → degree n (f j) x ≤ 2)
    (base : ∀ x, (∑ j, bit (f j x)) ≤ 3) :
    ∃ x, let m := ∑ j, bit (f j x)
         30 < (∑ j, degree n (f j) x) + m + m*(10-m) := by
  classical
  let V : ℤ := 2^n
  let M (x : Cube n) : ℤ := ∑ j, bit (f j x)
  let G (x : Cube n) : ℤ := ∑ j, degree n (f j) x
  let Q (x : Cube n) : ℤ := M x / 3
  have A (j) := sheet_price n (f j) (nonempty j) (inside j)
  have hM : 10*V ≤ 4*total n M := calc
    10*V = ∑ _j : Fin 10, V := by simp
    _ ≤ ∑ j, 4*mass n (f j) := Finset.sum_le_sum fun j _ => (A j).1
    _ = _ := by simp only [M, mass, total_sum, Finset.mul_sum]
  have hG : 10*(2*V) ≤ total n G + 4*total n M := calc
    10*(2*V) = ∑ _j : Fin 10, 2*V := by simp
    _ ≤ ∑ j, (total n (degree n (f j)) + 4*mass n (f j)) :=
      Finset.sum_le_sum fun j _ => (A j).2
    _ = _ := by simp only [G, M, mass, total_sum, Finset.sum_add_distrib, Finset.mul_sum]
  by_contra! bad
  have localBound (x : Cube n) : G x + 9*M x + (-3)*Q x ≤ 30 := by
    have h : G x + M x + M x*(10-M x) ≤ 30 := le_of_not_gt (bad x)
    have hi : M x ≤ 3 := base x
    have lo : 0 ≤ M x := Finset.sum_nonneg fun j _ => by cases f j x <;> decide
    have casesM : M x = 0 ∨ M x = 1 ∨ M x = 2 ∨ M x = 3 := by omega
    rcases casesM with e|e|e|e <;> norm_num [Q, e] at h ⊢ <;> omega
  have U := total_mono n _ _ localBound
  simp only [total_add, total_mul, total_const] at U
  change total n G + 9*total n M + (-3)*total n Q ≤ V*30 at U
  have remBound (x : Cube n) : 3*Q x ≤ M x := by dsimp [Q]; omega
  have D := total_mono n _ _ remBound
  rw [total_mul] at D
  have impossible : 3 ∣ 10*V := ⟨4*total n Q, by omega⟩
  have mod_pow (k : ℕ) : (2:ℤ)^k % 3 ≠ 0 := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  obtain ⟨z, hz⟩ := impossible
  have nz : V % 3 ≠ 0 := mod_pow n
  omega

private theorem double_charge (a : Fin 10 → Bool) (c : Fin 10 → Fin 10 → Bool)
    (sym : ∀ i j, c i j = c j i) (diag : ∀ i, c i i = false) :
    (∑ i, bit (a i)) + (∑ i, bit (a i)) * (10 - ∑ i, bit (a i)) ≤
      ∑ i, ∑ j, gap (a i) (c i j) := by
  classical
  let u (i j : Fin 10) := bit (a i) * (1 - bit (a j))
  let v (i j : Fin 10) := gap (a i) (c i j)
  have cell (i j : Fin 10) :
      u i j + u j i + (if i = j then 2*bit (a i) else 0) ≤ v i j + v j i := by
    by_cases h : i = j
    · subst j
      cases ha : a i <;> norm_num [u, v, ha, diag, bit, gap]
    · simp only [u, v, if_neg h, sym j i]
      cases a i <;> cases a j <;> cases c i j <;> decide
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => cell i j
  simp only [Finset.sum_add_distrib] at H
  have transpose (w : Fin 10 → Fin 10 → ℤ) :
      (∑ i, ∑ j, w j i) = ∑ i, ∑ j, w i j := Finset.sum_comm
  have hu : (∑ i, ∑ j, u i j) = (∑ i, bit (a i)) * (10 - ∑ i, bit (a i)) := calc
    (∑ i, ∑ j, u i j) = ∑ i, bit (a i) * (∑ j, (1 - bit (a j))) := by
      simp only [u, Finset.mul_sum]
    _ = _ := by simp [← Finset.sum_mul, Finset.sum_sub_distrib]
  have hd : (∑ i : Fin 10, ∑ j : Fin 10, if i = j then 2*bit (a i) else 0) =
      2 * ∑ i, bit (a i) := by simp [Finset.mul_sum]
  rw [transpose u, transpose v, hu, hd] at H
  change _ ≤ ∑ i, ∑ j, v i j
  omega

private theorem flip_swap {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [flip, ha, hb]

private theorem flip_twice {I : Type} (x : I → Bool) (A : Finset I) :
    flip (flip x A) A = x := by
  classical
  funext i
  by_cases h : i ∈ A <;> simp [flip, h]

noncomputable def walk {I : Type} :
    (L : List I) → (I → Bool) → Cube L.length → (I → Bool)
  | [], x, _ => x
  | i :: L, x, z => walk L (if z.1 then flip x {i} else x) z.2

private theorem walk_flip {I : Type} (L : List I) :
    ∀ x (B : Finset I) z, walk L (flip x B) z = flip (walk L x z) B := by
  induction L with
  | nil => intros; rfl
  | cons i L ih =>
    rintro x B ⟨b, z⟩
    cases b with
    | false => exact ih x B z
    | true =>
      change walk L (flip (flip x B) {i}) z = flip (walk L (flip x {i}) z) B
      rw [flip_swap x B {i}]
      exact ih _ _ _

private noncomputable def hit {I : Type} (f : (I → Bool) → Bool) (y : I → Bool)
    (k : I) : ℤ := gap (f y) (f (flip y {k}))

private theorem hit_nonneg {I : Type} (f : (I → Bool) → Bool) (y : I → Bool)
    (k : I) : 0 ≤ hit f y k := by
  unfold hit gap
  split <;> decide

private theorem degree_walk {I : Type} [DecidableEq I] (f : (I → Bool) → Bool)
    (L : List I) : L.Nodup → ∀ x u,
    degree L.length (fun z => f (walk L x z)) u =
      ∑ i ∈ L.toFinset, hit f (walk L x u) i := by
  induction L with
  | nil => intros; simp [degree]
  | cons i L ih =>
    rintro h x ⟨b, u⟩
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp h
    have hni : i ∉ L.toFinset := by simpa using hi
    cases b with
    | false =>
      change degree L.length (fun z => f (walk L x z)) u +
        gap (f (walk L x u)) (f (walk L (flip x {i}) u)) =
        ∑ k ∈ (i :: L).toFinset, hit f (walk L x u) k
      rw [ih hl, List.toFinset_cons, Finset.sum_insert hni, walk_flip]
      exact add_comm _ _
    | true =>
      change degree L.length (fun z => f (walk L (flip x {i}) z)) u +
        gap (f (walk L (flip x {i}) u)) (f (walk L x u)) =
        ∑ k ∈ (i :: L).toFinset, hit f (walk L (flip x {i}) u) k
      rw [ih hl, List.toFinset_cons, Finset.sum_insert hni]
      have rev : walk L x u = flip (walk L (flip x {i}) u) {i} := by
        rw [walk_flip, flip_twice]
      rw [rev]
      exact add_comm _ _

private theorem at_le_global {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (y : I → Bool) :
    sensitivityAt f y ≤ sensitivity f := by
  classical
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ y)

private theorem projected_star {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → Bool) (hs : sensitivity f ≤ 3) (y : I → Bool)
    (L : List I) (e : Fin 10 ↪ I) (out : ∀ j, e j ∉ L) :
    (∑ i ∈ L.toFinset, hit f y i) + (∑ j, hit f y (e j)) ≤ 3 := by
  classical
  have point (i : I) : hit f y i = if f (flip y {i}) ≠ f y then 1 else 0 := by
    unfold hit gap
    split_ifs <;> simp_all
  have count : (∑ i, hit f y i) = (sensitivityAt f y : ℤ) := by
    simp [point, Finset.sum_ite, sensitivityAt]
  have all : (∑ i, hit f y i) ≤ 3 := by
    rw [count]
    have hn : sensitivityAt f y ≤ 3 := (at_le_global f y).trans hs
    exact_mod_cast hn
  have hd : Disjoint L.toFinset (Finset.univ.map e) := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ht
    exact out j (by simpa using hi)
  have H := Finset.sum_le_sum_of_subset_of_nonneg (f := hit f y)
    (Finset.subset_univ (L.toFinset ∪ Finset.univ.map e))
    (fun i _ _ => hit_nonneg f y i)
  rw [Finset.sum_union hd] at H
  simpa only [Finset.sum_map] using H.trans all

theorem no_ten_extensions {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hs : sensitivity f ≤ 3) (x : I → Bool) (L : List I) (nd : L.Nodup)
    (e : Fin 10 ↪ I) (out : ∀ j, e j ∉ L)
    (clean : ∀ u, f (walk L x u) = false)
    (alive : ∀ j, ∃ u, f (walk L (flip x {e j}) u) = true) : False := by
  classical
  let g (j : Fin 10) (u : Cube L.length) := f (walk L (flip x {e j}) u)
  let c (i j : Fin 10) (u : Cube L.length) := f (flip (walk L (flip x {e i}) u) {e j})
  have diag (i u) : c i i u = false := by simp only [c, walk_flip, flip_twice, clean]
  have sym (i j u) : c i j u = c j i u := by
    simp only [c, walk_flip]
    exact congrArg f (flip_swap _ _ _)
  have sheet (i u) : degree L.length (g i) u + (∑ j, gap (g i u) (c i j u)) ≤ 3 := by
    dsimp only [g]
    rw [degree_walk f L nd]
    exact projected_star f hs _ L e out
  have inside (i u) (hi : g i u = true) : degree L.length (g i) u ≤ 2 := by
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => gap (g i u) (c i j u))
      (fun j _ => by unfold gap; split <;> decide) (Finset.mem_univ i)
    have one : gap (g i u) (c i i u) = 1 := by rw [hi, diag]; decide
    rw [one] at h
    have b := sheet i u
    omega
  have base (u) : (∑ j, bit (g j u)) ≤ 3 := by
    have ext (j) : bit (g j u) = hit f (walk L x u) (e j) := by
      simp only [g, walk_flip, hit, clean u]
      cases f (flip (walk L x u) {e j}) <;> decide
    simp_rw [ext]
    have b := projected_star f hs (walk L x u) L e out
    have nn : 0 ≤ ∑ i ∈ L.toFinset, hit f (walk L x u) i :=
      Finset.sum_nonneg fun i _ => hit_nonneg _ _ _
    omega
  obtain ⟨u, hu⟩ := ten_sheet_overload L.length g alive inside base
  have cross := double_charge (fun i => g i u) (fun i j => c i j u)
    (fun i j => sym i j u) (fun i => diag i u)
  have b : (∑ i, degree L.length (g i) u) +
      (∑ i, ∑ j, gap (g i u) (c i j u)) ≤ 30 := by
    simpa [Finset.sum_add_distrib] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => sheet i u)
  dsimp only at hu
  omega

private theorem walk_range {I : Type} (L : List I) (x y : I → Bool) :
    (∃ u, walk L x u = y) ↔ ∀ k ∉ L, y k = x k := by
  classical
  induction L generalizing x with
  | nil =>
    constructor
    · rintro ⟨u, rfl⟩ k _
      rfl
    · intro h
      exact ⟨(), funext fun i => (h i (by simp)).symm⟩
  | cons i L ih =>
    constructor
    · rintro ⟨⟨b,u⟩, hu⟩ k hk
      have hn : k ∉ L := fun h => hk (List.mem_cons_of_mem _ h)
      have ne : k ≠ i := fun h => hk (by simp [h])
      cases b with
      | false => exact (ih x).mp ⟨u,hu⟩ k hn
      | true =>
        have h := (ih (flip x {i})).mp ⟨u,hu⟩ k hn
        simpa [flip, ne] using h
    · intro h
      by_cases same : y i = x i
      · have a : ∀ k ∉ L, y k = x k := by
          intro k hk
          by_cases e : k = i
          · simpa only [e] using same
          · exact h k (by simp [e,hk])
        obtain ⟨u,hu⟩ := (ih x).mpr a
        exact ⟨(false,u),hu⟩
      · have inv : y i = !(x i) := by
          cases hy : y i <;> cases hx : x i <;> simp_all
        have a : ∀ k ∉ L, y k = flip x {i} k := by
          intro k hk
          by_cases e : k = i
          · subst k
            simpa [flip] using inv
          · simpa [flip,e] using h k (by simp [e,hk])
        obtain ⟨u,hu⟩ := (ih (flip x {i})).mpr a
        exact ⟨(true,u),hu⟩

theorem rejecting_certificate {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hs : sensitivity f ≤ 3) (x : I → Bool) (hx : f x = false) :
    ∃ T : Finset I, T.card ≤ 9 ∧
      ∀ y : I → Bool, (∀ i ∈ T, y i = x i) → f y = false := by
  classical
  let clean (D : Finset I) := ∀ y : I → Bool, (∀ i ∉ D, y i = x i) → f y = false
  let F : Finset (Finset I) := Finset.univ.filter clean
  have memF (D : Finset I) : D ∈ F ↔ clean D := by simp [F]
  have empty : clean ∅ := by
    intro y h
    have e : y = x := funext fun i => h i (by simp)
    rwa [e]
  obtain ⟨D,hd,hmax⟩ := Finset.exists_max_image F Finset.card ⟨∅,(memF ∅).mpr empty⟩
  have cleanD := (memF D).mp hd
  have face (u) : f (walk D.toList x u) = false := by
    apply cleanD
    intro i hi
    exact (walk_range D.toList x _).mp ⟨u,rfl⟩ i (by simpa using hi)
  have alive (k : I) (hk : k ∉ D) :
      ∃ u, f (walk D.toList (flip x {k}) u) = true := by
    by_contra no
    have larger : clean (insert k D) := by
      intro y hy
      by_cases same : y k = x k
      · apply cleanD
        intro i hi
        by_cases e : i = k
        · simpa only [e] using same
        · exact hy i (by simp [e,hi])
      · have inv : y k = !(x k) := by
          cases hv : y k <;> cases hb : x k <;> simp_all
        have agree : ∀ i ∉ D.toList, y i = flip x {k} i := by
          intro i hi
          have hn : i ∉ D := by simpa using hi
          by_cases e : i = k
          · subst i
            simpa [flip] using inv
          · simpa [flip,e] using hy i (by simp [e,hn])
        obtain ⟨u,hu⟩ := (walk_range D.toList (flip x {k}) y).mpr agree
        cases h : f y with
        | false => rfl
        | true => exact False.elim (no ⟨u, by rw [hu,h]⟩)
    have bound := hmax (insert k D) ((memF _).mpr larger)
    rw [Finset.card_insert_of_notMem hk] at bound
    omega
  let T := Finset.univ \ D
  have small : T.card ≤ 9 := by
    by_contra! h
    have ht10 : 10 ≤ T.card := by omega
    have sz : 10 ≤ Fintype.card ↥T := by simpa using ht10
    let inj : Fin 10 ↪ Fin (Fintype.card ↥T) :=
      ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt sz⟩,
       fun j k eq => Fin.ext (congrArg (fun z : Fin (Fintype.card ↥T) => z.val) eq)⟩
    let a := inj.trans (Fintype.equivFin ↥T).symm.toEmbedding
    let e : Fin 10 ↪ I :=
      ⟨fun j => (a j).val, fun j k eq => a.injective (Subtype.ext eq)⟩
    have out (j : Fin 10) : e j ∉ D := (Finset.mem_sdiff.mp (a j).property).2
    exact no_ten_extensions f hs x D.toList D.nodup_toList e
      (fun j => by simpa using out j) face (fun j => alive _ (out j))
  refine ⟨T,small,?_⟩
  intro y hy
  exact cleanD y (fun i hi => hy i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩))

theorem fractional_at_three {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (hs : sensitivity f ≤ 3)
    (x : I → Bool) (hx : f x = false) (B : J → Finset I) (w : J → ℝ)
    (cross : ∀ j, f (flip x (B j)) = true) (hw : ∀ j, 0 ≤ w j)
    (load : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ 1) :
    ∑ j, w j ≤ 9 := by
  classical
  obtain ⟨T,ht,cert⟩ := rejecting_certificate f hs x hx
  have row (j : J) : w j ≤ ∑ i ∈ T, if i ∈ B j then w j else 0 := by
    have meet : ∃ i ∈ T, i ∈ B j := by
      by_contra! dis
      have h := cert (flip x (B j)) (fun i hi => by simp [flip,dis i hi])
      rw [cross j] at h
      contradiction
    obtain ⟨i,hi,mem⟩ := meet
    have h := Finset.single_le_sum (s := T)
      (f := fun k => if k ∈ B j then w j else 0)
      (fun k _ => by split <;> first | exact hw j | exact le_rfl) hi
    simpa only [if_pos mem] using h
  calc
    ∑ j, w j ≤ ∑ j, ∑ i ∈ T, if i ∈ B j then w j else 0 :=
      Finset.sum_le_sum fun j _ => row j
    _ = ∑ i ∈ T, ∑ j, if i ∈ B j then w j else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ T, (1:ℝ) := Finset.sum_le_sum fun i _ => load i
    _ = (T.card : ℝ) := by simp
    _ ≤ 9 := by exact_mod_cast ht

end TenSheets
```
