```lean
namespace Shift13Classification

abbrev Site := Fin 4 → ℕ
abbrev Dir := Fin 4 → ℤ

inductive Kind where
  | edge | mid | face

def delta : Kind → Dir
  | .edge => ![0,0,1,-1]
  | .mid => ![1,1,-1,-1]
  | .face => ![-3,1,1,1]

def OnLine (d : Dir) (p q : Site) : Prop :=
  ∃ h : ℤ, ∀ j, (q j : ℤ) = (p j : ℤ) + h * d j

inductive Shape (n : ℕ) where
  | edge (a b : ℕ) (valid : a+b ≤ n)
  | mid (l b : ℕ) (valid : 2*l+b ≤ n)
  | face (c d : ℕ) (valid : c+d ≤ n)

def kind {n : ℕ} : Shape n → Kind
  | .edge .. => .edge
  | .mid .. => .mid
  | .face .. => .face

def length {n : ℕ} : Shape n → ℕ
  | .edge a b _ => n-a-b+1
  | .mid l _ _ => l+1
  | .face c d _ => (n-c-d)/3+1

def path {n : ℕ} (s : Shape n) (t : ℕ) : Site :=
  match s with
  | .edge a b _ => ![a,b,t,n-a-b-t]
  | .mid l b _ => ![t,t+b,l-t,l-t+(n-2*l-b)]
  | .face c d _ => ![n-c-d-3*t,t,t+c,t+d]

def ordered : Kind → Site → Prop
  | .edge, _ => True
  | .mid, p => p 0 ≤ p 1 ∧ p 2 ≤ p 3
  | .face, p => p 1 ≤ p 2 ∧ p 1 ≤ p 3

def tidy (k : Kind) (p : Site) : Equiv.Perm (Fin 4) :=
  match k with
  | .edge => Equiv.refl _
  | .mid =>
    (if p 0 ≤ p 1 then Equiv.refl _ else Equiv.swap 0 1).trans
      (if p 2 ≤ p 3 then Equiv.refl _ else Equiv.swap 2 3)
  | .face =>
    if p 1 ≤ p 2 ∧ p 1 ≤ p 3 then Equiv.refl _
    else if p 2 ≤ p 3 then Equiv.swap 1 2 else Equiv.swap 1 3

theorem tidy_spec (k : Kind) (p : Site) :
    ordered k (p ∘ tidy k p) ∧ ∀ j, delta k (tidy k p j) = delta k j := by
  cases k with
  | edge => exact ⟨trivial, fun _ => rfl⟩
  | mid =>
    unfold tidy
    split_ifs <;> constructor
    all_goals first
      | intro j; fin_cases j <;> decide
      | norm_num [ordered, Function.comp_apply, Equiv.swap_apply_def] <;> omega
  | face =>
    unfold tidy
    split_ifs <;> constructor
    all_goals first
      | intro j; fin_cases j <;> decide
      | norm_num [ordered, Function.comp_apply, Equiv.swap_apply_def] <;> omega

theorem canonical_line (n : ℕ) (k : Kind) (p : Site)
    (hn : p 0 + p 1 + p 2 + p 3 = n) (ho : ordered k p) :
    ∃ s : Shape n, kind s = k ∧
      ∀ q : Site, OnLine (delta k) p q → ∃ t : Fin (length s), path s t = q := by
  cases k with
  | edge =>
    let s : Shape n := .edge (p 0) (p 1) (by omega)
    refine ⟨s,rfl,?_⟩
    rintro q ⟨h,hh⟩
    have h₀ := hh 0
    have h₁ := hh 1
    have h₂ := hh 2
    have h₃ := hh 3
    simp [delta] at h₀ h₁ h₂ h₃
    refine ⟨⟨q 2, by dsimp [s,length]; omega⟩, ?_⟩
    funext j
    fin_cases j <;> simp [s,path] <;> omega
  | mid =>
    change p 0 ≤ p 1 ∧ p 2 ≤ p 3 at ho
    let s : Shape n := .mid (p 0 + p 2) (p 1 - p 0) (by omega)
    refine ⟨s,rfl,?_⟩
    rintro q ⟨h,hh⟩
    have h₀ := hh 0
    have h₁ := hh 1
    have h₂ := hh 2
    have h₃ := hh 3
    simp [delta] at h₀ h₁ h₂ h₃
    refine ⟨⟨q 0, by dsimp [s,length]; omega⟩, ?_⟩
    funext j
    fin_cases j <;> simp [s,path] <;> omega
  | face =>
    change p 1 ≤ p 2 ∧ p 1 ≤ p 3 at ho
    let s : Shape n := .face (p 2 - p 1) (p 3 - p 1) (by omega)
    refine ⟨s,rfl,?_⟩
    rintro q ⟨h,hh⟩
    have h₀ := hh 0
    have h₁ := hh 1
    have h₂ := hh 2
    have h₃ := hh 3
    simp [delta] at h₀ h₁ h₂ h₃
    refine ⟨⟨q 1, by dsimp [s,length]; omega⟩, ?_⟩
    funext j
    fin_cases j <;> simp [s,path] <;> omega

-- Choose the shape and permutation once per occupied line, not once per site.
theorem classify_line (n : ℕ) (k : Kind) (d : Dir) (p : Site)
    (hn : ∑ j, p j = n) (π : Equiv.Perm (Fin 4))
    (hd : ∀ j, d (π j) = delta k j) :
    ∃ (s : Shape n) (σ : Equiv.Perm (Fin 4)), kind s = k ∧
      ∀ q : Site, OnLine d p q →
        q ∈ Finset.univ.image (fun t : Fin (length s) => path s t ∘ σ) := by
  classical
  let ρ := tidy k (p ∘ π)
  let τ := ρ.trans π
  obtain ⟨ho,hδ⟩ := tidy_spec k (p ∘ π)
  have he (j : Fin 4) : d (τ j) = delta k j := (hd (ρ j)).trans (hδ j)
  have hn' : (p ∘ τ) 0 + (p ∘ τ) 1 + (p ∘ τ) 2 + (p ∘ τ) 3 = n := by
    have h := (Equiv.sum_comp τ p).trans hn
    simpa [Function.comp_apply, Fin.sum_univ_succ, Nat.add_assoc] using h
  obtain ⟨s,hk,hs⟩ := canonical_line n k (p ∘ τ) hn' ho
  refine ⟨s,τ.symm,hk,?_⟩
  rintro q ⟨h,hl⟩
  obtain ⟨t,ht⟩ := hs (q ∘ τ) ⟨h, fun j => by
    simpa only [Function.comp_apply, he] using hl (τ j)⟩
  apply Finset.mem_image.mpr
  refine ⟨t, Finset.mem_univ _, ?_⟩
  funext j
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun ht (τ.symm j)

end Shift13Classification
```
