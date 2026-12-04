```lean
#check Finset.Nat.sum_antidiagonal_eq_sum_range_succ
#check Polynomial.coeff_mul
#check Polynomial.coeff_mulₓ
#check Polynomial.eval_eq_sum_range
#check Finset.sum_bij
#check Equiv.sum_comp

noncomputable section
open scoped Classical

abbrev TgLit (W : Type) := W × Bool
abbrev TgTriple (W : Type) := TgLit W × TgLit W × TgLit W

def tgHit {W : Type} (e : W → Bool) (c : TgTriple W) : Prop :=
  e c.1.1 = c.1.2 ∨ e c.2.1.1 = c.2.1.2 ∨ e c.2.2.1 = c.2.2.2

-- One selector per ordered signed triple and one independent tag per wire.
def tgTable (W F : Type) [Fintype W] [CommRing F] :
    MvPolynomial (W ⊕ TgTriple W) F :=
  ∑ e : W → Bool,
    (∏ i : W, if e i then X (.inl i) else 1) *
    ∏ c : TgTriple W, if tgHit e c then 1 else 1 - X (.inr c)

def tgWeight {W F V : Type} [CommRing F] (w : W → F ⊕ V) (i : W) :
    MvPolynomial V F :=
  (w i).elim C X

def tgCoords {W F V : Type} [CommRing F] (S : Finset (TgTriple W)) (w : W → F ⊕ V) :
    W ⊕ TgTriple W → MvPolynomial V F :=
  Sum.elim (tgWeight w) (fun c => if c ∈ S then 1 else 0)

def tgFiltered {W F V : Type} [Fintype W] [CommRing F] (S : Finset (TgTriple W))
    (w : W → F ⊕ V) : MvPolynomial V F :=
  ∑ e : W → Bool, if ∀ c ∈ S, tgHit e c then
    ∏ i : W, if e i then tgWeight w i else 1 else 0

theorem tgMask_eq {A K : Type} [CommRing A] [Fintype K] (S : Finset K)
    (ok : K → Prop) :
    (∏ c : K, if ok c then (1 : A) else 1 - (if c ∈ S then 1 else 0)) =
      if ∀ c ∈ S, ok c then 1 else 0 := by
  classical
  by_cases h : ∀ c ∈ S, ok c
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro c _
    by_cases hc : c ∈ S
    · simp [h c hc]
    · simp [hc]
  · rw [if_neg h]
    push Not at h
    obtain ⟨c, hc, hn⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc, hn])

theorem tgTable_projection {W F V : Type} [Fintype W] [CommRing F]
    (S : Finset (TgTriple W)) (w : W → F ⊕ V) :
    aeval (tgCoords S w) (tgTable W F) = tgFiltered S w := by
  classical
  rw [tgTable, map_sum, tgFiltered]
  apply Finset.sum_congr rfl
  intro e _
  have ht (i : W) :
      aeval (tgCoords S w) (if e i then X (.inl i) else 1) =
        if e i then tgWeight w i else 1 := by
    cases he : e i <;> simp [he, tgCoords]
  have hc (c : TgTriple W) :
      aeval (tgCoords S w) (if tgHit e c then 1 else 1 - X (.inr c)) =
        if tgHit e c then 1 else 1 - (if c ∈ S then 1 else 0) := by
    by_cases h : tgHit e c <;> simp [h, tgCoords]
  simp only [map_mul, map_prod, ht, hc, tgMask_eq]
  by_cases h : ∀ c ∈ S, tgHit e c <;> simp [h]

theorem tgCoords_var_or_const {W F V : Type} [CommRing F] (S : Finset (TgTriple W))
    (w : W → F ⊕ V) (j : W ⊕ TgTriple W) :
    (∃ v : V, tgCoords S w j = X v) ∨ (∃ a : F, tgCoords S w j = C a) := by
  classical
  cases j with
  | inl i =>
    cases h : w i with
    | inl a => exact Or.inr ⟨a, by simp [tgCoords, tgWeight, h]⟩
    | inr v => exact Or.inl ⟨v, by simp [tgCoords, tgWeight, h]⟩
  | inr c =>
    by_cases h : c ∈ S
    · exact Or.inr ⟨1, by simp [tgCoords, h]⟩
    · exact Or.inr ⟨0, by simp [tgCoords, h]⟩

end
```
