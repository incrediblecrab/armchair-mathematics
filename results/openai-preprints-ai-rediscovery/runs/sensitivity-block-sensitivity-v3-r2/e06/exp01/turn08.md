```lean
namespace FCMin

noncomputable section

variable {I : Type}

def delta (B : Finset I) (f : (I → Bool) → Bool) (x : I → Bool) : Bool :=
  f (flip x B) != f x

def Degree : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | k + 1, f => ∀ B : Finset I, Degree k (delta B f)

theorem twice (B : Finset I) (x : I → Bool) : flip (flip x B) B = x := by
  classical
  funext i
  by_cases hi : i ∈ B <;> simp [flip, hi]

@[simp] theorem delta_true (B : Finset I) (f : (I → Bool) → Bool) (x : I → Bool) :
    delta B f x = true ↔ f (flip x B) ≠ f x := by simp [delta]

def shiftEquiv (B : Finset I) : (I → Bool) ≃ (I → Bool) where
  toFun x := flip x B
  invFun x := flip x B
  left_inv := twice B
  right_inv := twice B

theorem degree_false (k : ℕ) : Degree (I := I) k (fun _ => false) := by
  induction k with
  | zero => intro x y; rfl
  | succ k ih => intro B; exact ih

theorem degree_xor (k : ℕ) (f g : (I → Bool) → Bool)
    (hf : Degree k f) (hg : Degree k g) : Degree k (fun x => f x != g x) := by
  induction k generalizing f g with
  | zero =>
    intro x y
    change (f x != g x) = (f y != g y)
    rw [hf x y, hg x y]
  | succ k ih =>
    intro B
    have he : delta B (fun x => f x != g x) = fun x => delta B f x != delta B g x := by
      funext x
      change ((f (flip x B) != g (flip x B)) != (f x != g x)) =
        ((f (flip x B) != f x) != (g (flip x B) != g x))
      cases f (flip x B) <;> cases f x <;> cases g (flip x B) <;> cases g x <;> rfl
    rw [he]
    exact ih _ _ (hf B) (hg B)

def par {J : Type} (U : Finset J) (a : J → (I → Bool) → Bool) (x : I → Bool) : Bool :=
  decide ((∑ j ∈ U, (a j x).toNat) % 2 = 1)

theorem degree_par {J : Type} (k : ℕ) (a : J → (I → Bool) → Bool)
    (ha : ∀ j, Degree k (a j)) (U : Finset J) : Degree k (par U a) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    have he : par ∅ a = fun _ => false := by funext x; simp [par]
    rw [he]
    exact degree_false k
  | @insert j U hj ih =>
    have he : par (insert j U) a = fun x => a j x != par U a x := by
      funext x
      simp only [par, Finset.sum_insert hj]
      cases h : a j x <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add]
      · cases h' : decide ((∑ t ∈ U, (a t x).toNat) % 2 = 1) <;> rfl
      · by_cases hr : (∑ t ∈ U, (a t x).toNat) % 2 = 1
        · have hs : (1 + ∑ t ∈ U, (a t x).toNat) % 2 ≠ 1 := by omega
          simp [hr, hs]
        · have hs : (1 + ∑ t ∈ U, (a t x).toNat) % 2 = 1 := by omega
          simp [hr, hs]
    rw [he]
    exact degree_xor k _ _ (ha j) ih

variable [Fintype I]

def supp (f : (I → Bool) → Bool) : Finset (I → Bool) :=
  Finset.univ.filter fun x => f x = true

@[simp] theorem mem_supp (f : (I → Bool) → Bool) (x : I → Bool) :
    x ∈ supp f ↔ f x = true := by classical simp [supp]

theorem card_shift (B : Finset I) (f : (I → Bool) → Bool) :
    (supp (fun x => f (flip x B))).card = (supp f).card := by
  classical
  have he : supp (fun x => f (flip x B)) = (supp f).map (shiftEquiv B).toEmbedding := by
    ext x
    rw [mem_supp, Finset.mem_map]
    constructor
    · intro hx
      exact ⟨flip x B, (mem_supp _ _).mpr hx, twice B x⟩
    · rintro ⟨y, hy, he⟩
      change flip y B = x at he
      rw [← he, twice]
      exact (mem_supp _ _).mp hy
  rw [he, Finset.card_map]

theorem delta_subset (B : Finset I) (f : (I → Bool) → Bool) :
    supp (delta B f) ⊆ supp f ∪ supp (fun x => f (flip x B)) := by
  classical
  intro x hx
  have hn := (delta_true _ _ _).mp ((mem_supp _ _).mp hx)
  simp only [Finset.mem_union, mem_supp]
  cases h₁ : f x <;> cases h₂ : f (flip x B) <;> simp_all

theorem delta_bound (B : Finset I) (f : (I → Bool) → Bool) :
    (supp (delta B f)).card ≤ 2 * (supp f).card := by
  classical
  have ha := Finset.card_le_card (delta_subset B f)
  have hb := Finset.card_union_le (supp f) (supp (fun x => f (flip x B)))
  rw [card_shift] at hb
  omega

private theorem full_lower (k : ℕ) (f : (I → Bool) → Bool) (hf : ∀ x, f x = true) :
    Fintype.card (I → Bool) ≤ 2 ^ k * (supp f).card := by
  classical
  have he : supp f = Finset.univ := by ext x; simp [hf]
  rw [he, Finset.card_univ]
  have h₀ : 0 < (2 : ℕ) ^ k := by positivity
  have h₁ : 1 ≤ (2 : ℕ) ^ k := by omega
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right (Fintype.card (I → Bool)) h₁

theorem weight_lower (k : ℕ) (f : (I → Bool) → Bool)
    (hd : Degree k f) (hn : ∃ x, f x = true) :
    Fintype.card (I → Bool) ≤ 2 ^ k * (supp f).card := by
  classical
  induction k generalizing f with
  | zero =>
    obtain ⟨x, hx⟩ := hn
    exact full_lower 0 f fun y => (hd y x).trans hx
  | succ k ih =>
    by_cases hall : ∀ x, f x = true
    · exact full_lower _ _ hall
    obtain ⟨y, hy⟩ := not_forall.mp hall
    obtain ⟨x, hx⟩ := hn
    let B := Finset.univ.filter fun i => x i ≠ y i
    have hxy : flip x B = y := by
      funext i
      simp only [flip, B, Finset.mem_filter, Finset.mem_univ, true_and]
      cases x i <;> cases y i <;> simp
    have hv : delta B f x = true := (delta_true _ _ _).mpr (by rwa [hxy, hx])
    calc
      Fintype.card (I → Bool) ≤ 2 ^ k * (supp (delta B f)).card :=
        ih _ (hd B) ⟨x, hv⟩
      _ ≤ 2 ^ k * (2 * (supp f).card) := Nat.mul_le_mul_left _ (delta_bound B f)
      _ = 2 ^ (k + 1) * (supp f).card := by simp only [pow_succ, Nat.mul_assoc]

theorem sum_bool {J : Type} [Fintype J] (a : J → Bool) :
    (∑ j, (a j).toNat) = (Finset.univ.filter fun j => a j = true).card := by
  classical
  have he (j : J) : (a j).toNat = if a j = true then 1 else 0 := by
    cases a j <;> rfl
  simp [he, Finset.sum_boole]

theorem sum_delta (f : (I → Bool) → Bool) (x : I → Bool) :
    (∑ i : I, (delta {i} f x).toNat) = sensitivityAt f x := by
  classical
  rw [sum_bool]
  simp only [sensitivityAt, delta_true]

def oddStar (f : (I → Bool) → Bool) (x : I → Bool) : Bool :=
  decide (sensitivityAt f x % 2 = 1)

theorem odd_degree (f : (I → Bool) → Bool) (hf : Degree 4 f) :
    Degree 3 (oddStar f) := by
  have he : oddStar f = par Finset.univ (fun i : I => delta {i} f) := by
    funext x
    simp [oddStar, par, sum_delta]
  rw [he]
  exact degree_par _ _ (fun j => hf {j}) _

theorem odd_weight (f : (I → Bool) → Bool) :
    (supp (oddStar f)).card = ∑ x, sensitivityAt f x % 2 := by
  classical
  change (Finset.univ.filter fun x => oddStar f x = true).card = _
  rw [← sum_bool]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : sensitivityAt f x % 2 = 1
  · simp [oddStar, h]
  · have hh : sensitivityAt f x % 2 = 0 := by omega
    simp [oddStar, hh]

private theorem pointwise_eq {J : Type} [Fintype J] (g h : J → ℕ)
    (hle : ∀ j, g j ≤ h j) (hback : (∑ j, h j) ≤ ∑ j, g j)
    (j : J) : g j = h j := by
  classical
  by_contra hn
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset J))
    (fun t _ => hle t) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hle j) hn⟩
  omega

theorem quartic31_reduction (f : (I → Bool) → Bool)
    (hI : Fintype.card I = 31) (hf : Degree 4 f)
    (ha : ∀ i : I, ∃ x, f (flip x {i}) ≠ f x)
    (hcap : ∀ x, sensitivityAt f x ≤ 4)
    (ho : ∃ x, sensitivityAt f x % 2 = 1) :
    (∀ i : I, 8 * (supp (delta {i} f)).card = Fintype.card (I → Bool)) ∧
    8 * (supp (oddStar f)).card = Fintype.card (I → Bool) ∧
    ∀ x, sensitivityAt f x + sensitivityAt f x % 2 = 4 := by
  classical
  let M := Fintype.card (I → Bool)
  let w (i : I) := 8 * (supp (delta {i} f)).card
  have hw (i : I) : M ≤ w i := by
    obtain ⟨x, hx⟩ := ha i
    exact weight_lower 3 _ (hf {i}) ⟨x, (delta_true _ _ _).mpr hx⟩
  have hcard (g : (I → Bool) → Bool) : (supp g).card = ∑ x, (g x).toNat :=
    (sum_bool g).symm
  have hswap : (∑ i, w i) = 8 * ∑ x, sensitivityAt f x := by
    simp only [w, hcard]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [sum_delta]
  have hconst : (∑ _ : I, M) = 31 * M := by simp [hI, nsmul_eq_mul]
  have hlo : 31 * M ≤ ∑ i, w i := hconst ▸ Finset.sum_le_sum (fun i _ => hw i)
  obtain ⟨x₀, hx₀⟩ := ho
  have hp : M ≤ 8 * (supp (oddStar f)).card :=
    weight_lower 3 _ (odd_degree f hf) ⟨x₀, by simp [oddStar, hx₀]⟩
  rw [odd_weight] at hp
  have hpt (x : I → Bool) : sensitivityAt f x + sensitivityAt f x % 2 ≤ 4 := by
    have hh := hcap x
    omega
  have htotal : (∑ x, sensitivityAt f x) + (∑ x, sensitivityAt f x % 2) ≤ M * 4 := by
    calc
      _ = ∑ x, (sensitivityAt f x + sensitivityAt f x % 2) := Finset.sum_add_distrib.symm
      _ ≤ ∑ _ : I → Bool, (4 : ℕ) := Finset.sum_le_sum fun x _ => hpt x
      _ = _ := by simp [M, nsmul_eq_mul]
  have hb : (∑ i, w i) ≤ 31 * M := by omega
  have he : M * 4 ≤ (∑ x, sensitivityAt f x) + ∑ x, sensitivityAt f x % 2 := by omega
  refine ⟨fun i => (pointwise_eq (fun _ : I => M) w hw (hconst.symm ▸ hb) i).symm, ?_, ?_⟩
  · rw [odd_weight]
    change 8 * (∑ x, sensitivityAt f x % 2) = M
    omega
  · intro x
    exact pointwise_eq (fun z => sensitivityAt f z + sensitivityAt f z % 2)
      (fun _ : I → Bool => 4) hpt
      (by simpa [M, Finset.sum_add_distrib, nsmul_eq_mul] using he) x

end
end FCMin
```
