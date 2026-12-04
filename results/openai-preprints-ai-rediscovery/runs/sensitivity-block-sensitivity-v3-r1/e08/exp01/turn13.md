```lean
namespace SquareCompletion

def move {I : Type} (F : Set (Finset I)) (i p s : I) : Set (Finset I) :=
  {A | A = {p} ∨ A = {i,s} ∨ (A ∈ F ∧ A ≠ {i,p} ∧ A ≠ {s})}

def tight {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (F : Set (Finset I)) : Prop :=
  ∀ A ∈ F, ∀ B ⊆ A, (f (flip x B) ≠ f x ↔ B = A)

def dead {I : Type} (f : (I → Bool) → Bool) (y : I → Bool) (A : Finset I) : Prop :=
  ∀ B ⊆ A, f (flip y B) = f y

private theorem nonsingle {I : Type} {a b : I} (hab : a ≠ b) (v : I) :
    ({a,b} : Finset I) ≠ {v} := by
  classical
  intro eq
  have ha : a ∈ ({v} : Finset I) := eq ▸ (show a ∈ ({a,b} : Finset I) by simp)
  have hb : b ∈ ({v} : Finset I) := eq ▸ (show b ∈ ({a,b} : Finset I) by simp)
  exact hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)

private theorem pair_dead {I : Type} {f : (I → Bool) → Bool} {y : I → Bool}
    {F : Set (Finset I)} (h : tight f y F) {a b : I} (hab : a ≠ b)
    (pair : ({a,b} : Finset I) ∈ F) : dead f y {b} := by
  classical
  intro A hA
  by_contra hit
  have eq := (h _ pair A (hA.trans (by simp))).1 hit
  have ha : a ∈ A := eq.symm ▸ (show a ∈ ({a,b} : Finset I) by simp)
  exact hab (Finset.mem_singleton.mp (hA ha))

private theorem cancel_first {I : Type} (x : I → Bool) (i k s : I) (his : i ≠ s) :
    flip (flip (flip x {i}) {k}) {i,s} = flip (flip x {k}) {s} := by
  classical
  funext a
  by_cases h : a = i <;> by_cases g : a = k <;> by_cases e : a = s <;>
    simp_all [flip]

private theorem cancel_last {I : Type} (x : I → Bool) (k t : I) (hkt : k ≠ t) :
    flip (flip x {k}) {k,t} = flip x {t} := by
  classical
  funext a
  by_cases h : a = k <;> by_cases e : a = t <;> simp_all [flip]

-- Only one order of second exchange is assumed. The reverse row's entire
-- loss set is then determined: it consists of the singleton targets s and b
-- insofar as those singletons are present in the reverse packing.
theorem reverse_losses {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (F : Set (Finset I)) (i p k q s t b : I)
    (hip : i ≠ p) (hkt : k ≠ t) (his : i ≠ s) (hkb : k ≠ b)
    (hik : i ≠ k) (hiq : i ≠ q)
    (ht : ({t} : Finset I) ∈ F)
    (ti : tight f (flip x {i}) (move F i p s))
    (tk : tight f (flip x {k}) (move F k q t))
    (tf : tight f (flip (flip x {i}) {k}) (move (move F i p s) k q b))
    (ni : f (flip (flip x {i}) {k}) = f (flip x {i}))
    (nk : f (flip (flip x {i}) {k}) = f (flip x {k})) :
    s ≠ t ∧ ∀ A ∈ move F k q t, A ≠ {i,p} →
      (dead f (flip (flip x {i}) {k}) A ↔ A = {s} ∨ A = {b}) := by
  classical
  let y := flip (flip x {i}) {k}
  let G := move (move F i p s) k q b
  have pi : ({i,s} : Finset I) ∈ G := by
    refine Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), ?_, nonsingle his b⟩)
    intro e
    have mem : i ∈ ({k,q} : Finset I) := e ▸ (show i ∈ ({i,s} : Finset I) by simp)
    simp [hik, hiq] at mem
  have pk : ({k,t} : Finset I) ∈ move F k q t := Or.inr (Or.inl rfl)
  have pb : ({k,b} : Finset I) ∈ G := Or.inr (Or.inl rfl)
  have hst : s ≠ t := by
    intro eq
    have hit := (tf _ pi _ Finset.Subset.rfl).2 rfl
    rw [cancel_first x i k s his, eq, nk] at hit
    exact hit (pair_dead tk hkt pk _ Finset.Subset.rfl)
  have st : ({t} : Finset I) ∈ move F i p s :=
    Or.inr (Or.inr ⟨ht, (nonsingle hip t).symm, by simp [hst.symm]⟩)
  have ep : f (flip y {k,t}) ≠ f y := by
    dsimp [y]
    rw [cancel_last (flip x {i}) k t hkt, ni]
    exact (ti _ st _ Finset.Subset.rfl).2 rfl
  refine ⟨hst, ?_⟩
  intro A hA hD
  constructor
  · intro nohit
    by_contra! h
    have cross : f (flip y A) ≠ f y := by
      rcases hA with rfl | rfl | ⟨orig,hE,_⟩
      · exact (tf _ (Or.inl rfl : ({q} : Finset I) ∈ G) _ Finset.Subset.rfl).2 rfl
      · exact ep
      · have kept : A ∈ G :=
          Or.inr (Or.inr ⟨Or.inr (Or.inr ⟨orig,hD,h.1⟩), hE, h.2⟩)
        exact (tf _ kept _ Finset.Subset.rfl).2 rfl
    exact cross (nohit _ Finset.Subset.rfl)
  · rintro (rfl | rfl)
    · exact pair_dead tf his pi
    · exact pair_dead tf hkb pb

end SquareCompletion
```
