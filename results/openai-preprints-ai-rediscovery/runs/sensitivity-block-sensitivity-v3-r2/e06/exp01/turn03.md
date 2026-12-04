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

def shiftEquiv (B : Finset I) : (I → Bool) ≃ (I → Bool) where
  toFun x := flip x B
  invFun x := flip x B
  left_inv := twice B
  right_inv := twice B

variable [Fintype I]

def supp (f : (I → Bool) → Bool) : Finset (I → Bool) :=
  Finset.univ.filter fun x => f x = true

@[simp] theorem mem_supp (f : (I → Bool) → Bool) (x : I → Bool) :
    x ∈ supp f ↔ f x = true := by
  classical
  simp [supp]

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
      change f (flip x B) = true
      rw [← he, twice]
      exact (mem_supp _ _).mp hy
  rw [he, Finset.card_map]

theorem delta_subset (B : Finset I) (f : (I → Bool) → Bool) :
    supp (delta B f) ⊆ supp f ∪ supp (fun x => f (flip x B)) := by
  classical
  intro x hx
  have hn := (mem_supp _ _).mp hx
  change (f (flip x B) != f x) = true at hn
  simp only [Finset.mem_union, mem_supp]
  cases h₁ : f x <;> cases h₂ : f (flip x B) <;> simp_all

theorem delta_bound (B : Finset I) (f : (I → Bool) → Bool) :
    (supp (delta B f)).card ≤ 2 * (supp f).card := by
  classical
  have ha := Finset.card_le_card (delta_subset B f)
  have hb := Finset.card_union_le (supp f) (supp (fun x => f (flip x B)))
  rw [card_shift] at hb
  omega

theorem delta_strict (B : Finset I) (f : (I → Bool) → Bool)
    (x : I → Bool) (hx : f x = true) (hy : f (flip x B) = true) :
    (supp (delta B f)).card < 2 * (supp f).card := by
  classical
  have hn : x ∉ supp (delta B f) := by simp [delta, hx, hy]
  have hm : x ∈ supp f ∪ supp (fun z => f (flip z B)) :=
    Finset.mem_union_left _ ((mem_supp _ _).mpr hx)
  have ha := Finset.card_le_card (Finset.insert_subset hm (delta_subset B f))
  have hi : (insert x (supp (delta B f))).card = (supp (delta B f)).card + 1 := by
    simp [hn]
  have hb := Finset.card_union_le (supp f) (supp (fun z => f (flip z B)))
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
    have hfy : f y = false := by cases hh : f y <;> simp_all
    have hv : delta B f x = true := by simp [delta, hxy, hx, hfy]
    calc
      Fintype.card (I → Bool) ≤ 2 ^ k * (supp (delta B f)).card :=
        ih _ (hd B) ⟨x, hv⟩
      _ ≤ 2 ^ k * (2 * (supp f).card) := Nat.mul_le_mul_left _ (delta_bound B f)
      _ = 2 ^ (k + 1) * (supp f).card := by simp only [pow_succ, Nat.mul_assoc]

/-- Every translate of a minimum-weight support either equals it or misses it. -/
theorem tight_period_of_overlap (k : ℕ) (f : (I → Bool) → Bool)
    (hd : Degree (k + 1) f)
    (ht : 2 ^ (k + 1) * (supp f).card = Fintype.card (I → Bool))
    (B : Finset I) (x : I → Bool) (hx : f x = true) (hBx : f (flip x B) = true) :
    ∀ y, f (flip y B) = f y := by
  intro y
  by_contra hn
  have hv : delta B f y = true := by
    unfold delta
    cases h₁ : f (flip y B) <;> cases h₂ : f y <;> simp_all
  have hl := weight_lower k (delta B f) (hd B) ⟨y, hv⟩
  have hs := delta_strict B f x hx hBx
  have hm := Nat.mul_lt_mul_of_pos_left hs (by positivity : 0 < (2 : ℕ) ^ k)
  have he : 2 ^ k * (2 * (supp f).card) = 2 ^ (k + 1) * (supp f).card := by
    simp only [pow_succ, Nat.mul_assoc]
  rw [he, ht] at hm
  exact (not_lt_of_ge hl) hm

end
end FCMin
```
