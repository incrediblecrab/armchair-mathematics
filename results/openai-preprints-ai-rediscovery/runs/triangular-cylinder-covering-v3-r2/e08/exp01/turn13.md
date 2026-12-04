```lean
open Set MeasureTheory

namespace Shift13Finite

abbrev Site := Fin 4 → ℕ
abbrev Index (n : ℕ) :=
  (a : Fin (n+1)) × (b : Fin (n-a.val+1)) × Fin (n-a.val-b.val+1)

def site {n : ℕ} (p : Index n) : Site :=
  ![p.1.val, p.2.1.val, p.2.2.val, n-p.1.val-p.2.1.val-p.2.2.val]

theorem site_injective (n : ℕ) : Function.Injective (@site n) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  have ha : a = a' := Fin.ext (congrFun h 0)
  subst a'
  have hb : b = b' := Fin.ext (congrFun h 1)
  subst b'
  have hc : c = c' := Fin.ext (congrFun h 2)
  subst c'
  rfl

def sumLt : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => sumLt n f + f n

theorem sumLt_fin (n : ℕ) (f : ℕ → ℕ) : sumLt n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [sumLt]
  | succ n ih =>
    rw [sumLt, ih, Fin.sum_univ_castSucc]
    rfl

theorem total_on_sites (n : ℕ) (w : Site → ℕ) :
    (sumLt (n+1) fun a => sumLt (n-a+1) fun b => sumLt (n-a-b+1) fun c =>
      w ![a,b,c,n-a-b-c]) = ∑ x ∈ Finset.univ.image (@site n), w x := by
  classical
  rw [Finset.sum_image (fun _ _ _ _ h => site_injective n h)]
  simp only [sumLt_fin, Fintype.sum_sigma]
  rfl

inductive Shape (n : ℕ) where
  | edge (a b : ℕ) (valid : a+b ≤ n)
  | mid (l b : ℕ) (valid : 2*l+b ≤ n)
  | face (c d : ℕ) (valid : c+d ≤ n)

def length {n : ℕ} : Shape n → ℕ
  | .edge a b _ => n-a-b+1
  | .mid l _ _ => l+1
  | .face c d _ => (n-c-d)/3+1

def path {n : ℕ} (s : Shape n) (t : ℕ) : Site :=
  match s with
  | .edge a b _ => ![a,b,t,n-a-b-t]
  | .mid l b _ => ![t,t+b,l-t,l-t+(n-2*l-b)]
  | .face c d _ => ![n-c-d-3*t,t,t+c,t+d]

def cap {n : ℕ} (E M F : ℕ) : Shape n → ℕ
  | .edge .. => E
  | .mid .. => M
  | .face .. => F

def points {n : ℕ} (s : Shape n) (σ : Equiv.Perm (Fin 4)) : Finset Site :=
  Finset.univ.image (fun t : Fin (length s) => path s t ∘ σ)

theorem path_injective {n : ℕ} (s : Shape n) (σ : Equiv.Perm (Fin 4)) :
    Function.Injective (fun t : Fin (length s) => path s t ∘ σ) := by
  intro t u h
  have he (j : Fin 4) : path s t j = path s u j := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (σ.symm j)
  cases s with
  | edge a b v => exact Fin.ext (he 2)
  | mid l b v => exact Fin.ext (he 0)
  | face c d v => exact Fin.ext (he 1)

theorem line_sum {n : ℕ} (s : Shape n) (σ : Equiv.Perm (Fin 4))
    (w : Site → ℕ) (hsym : ∀ x (π : Equiv.Perm (Fin 4)), w (x ∘ π) = w x) :
    ∑ x ∈ points s σ, w x = sumLt (length s) (fun t => w (path s t)) := by
  classical
  rw [points, Finset.sum_image (fun _ _ _ _ h => path_injective s σ h), sumLt_fin]
  simp only [hsym]

theorem covered_weight {X L : Type*} [Fintype L] (U : Finset X) (C : L → Finset X)
    (w : X → ℕ) (hc : ∀ x ∈ U, ∃ i, x ∈ C i) :
    ∑ x ∈ U, w x ≤ ∑ i, ∑ x ∈ C i, w x := by
  classical
  calc
    _ ≤ ∑ x ∈ U, ∑ i, if x ∈ C i then w x else 0 := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨i,hi⟩ := hc x hx
      exact (if_pos hi : (if x ∈ C i then w x else 0) = w x).symm.le.trans
        (Finset.single_le_sum (f := fun j => if x ∈ C j then w x else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    _ = ∑ i, ∑ x ∈ U, if x ∈ C i then w x else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset (fun x hx => (Finset.mem_filter.mp hx).2)

theorem canonical_cover_row {n E M F W : ℕ} {L : Type*} [Fintype L]
    (s : L → Shape n) (σ : L → Equiv.Perm (Fin 4))
    (hc : ∀ p : Index n, ∃ i, site p ∈ points (s i) (σ i))
    (w : Site → ℕ) (hsym : ∀ x (π : Equiv.Perm (Fin 4)), w (x ∘ π) = w x)
    (hmass : W ≤ sumLt (n+1) fun a => sumLt (n-a+1) fun b => sumLt (n-a-b+1) fun c =>
      w ![a,b,c,n-a-b-c])
    (hcap : ∀ t : Shape n, sumLt (length t) (fun j => w (path t j)) ≤ cap E M F t) :
    W ≤ ∑ i, cap E M F (s i) := by
  classical
  rw [total_on_sites] at hmass
  refine hmass.trans ((covered_weight _ (fun i => points (s i) (σ i)) w ?_).trans ?_)
  · intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact hc p
  · apply Finset.sum_le_sum
    intro i _
    rw [line_sum (s i) (σ i) w hsym]
    exact hcap (s i)

end Shift13Finite
```
