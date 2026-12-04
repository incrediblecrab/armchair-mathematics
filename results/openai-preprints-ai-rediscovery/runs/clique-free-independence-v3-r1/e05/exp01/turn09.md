```lean
namespace IncLift

variable {I C V : Type}

def Off (i : I) (u v : I → C) : Prop := ∀ j, j ≠ i → u j = v j

def Along (E : I → Set V) (i : I) (p q : (I → C) × V) : Prop :=
  p.2 ∈ E i ∧ q.2 ∈ E i ∧ Off i p.1 q.1

theorem mismatch {i : I} {u v : I → C} (h : Off i u v) (hne : u ≠ v) :
    u i ≠ v i := by
  intro e
  apply hne
  funext j
  by_cases hj : j = i
  · simpa only [hj] using e
  · exact h j hj

variable (E : I → Set V) (σ : I → ((I → C) × V) → Bool)

def graph : SimpleGraph ((I → C) × V) where
  Adj p q := ∃ i, Along E i p q ∧ σ i p ≠ σ i q
  symm := ⟨by
    rintro p q ⟨i,⟨hp,hq,hoff⟩,hne⟩
    exact ⟨i,⟨hq,hp,fun j hj => (hoff j hj).symm⟩,hne.symm⟩⟩
  loopless := ⟨by rintro p ⟨i,_,h⟩; exact h rfl⟩

variable (lin : ∀ i j x y, x ∈ E i → y ∈ E i → x ∈ E j → y ∈ E j → x ≠ y → i = j)

include lin in
theorem unique_axis {p q : (I → C) × V} {i j : I} (hpq : p ≠ q)
    (hi : Along E i p q) (hj : Along E j p q) : i = j := by
  by_cases h : p.1 = q.1
  · exact lin i j p.2 q.2 hi.1 hi.2.1 hj.1 hj.2.1 (fun e => hpq (Prod.ext h e))
  · by_contra hn
    exact mismatch hi.2.2 h (hj.2.2 i hn)

theorem bool_triangle {a b c : Bool} (h : a ≠ b) (k : a ≠ c) (l : b ≠ c) : False := by
  cases a <;> cases b <;> cases c <;> simp_all

include lin in
theorem triangle_same_layer {p q z : (I → C) × V}
    (hpq : (graph E σ).Adj p q) (hpz : (graph E σ).Adj p z)
    (hqz : (graph E σ).Adj q z) : p.1 = q.1 := by
  obtain ⟨i,hi,bi⟩ := hpq
  obtain ⟨j,hj,bj⟩ := hpz
  obtain ⟨k,hk,bk⟩ := hqz
  by_contra hn
  have hd := mismatch hi.2.2 hn
  have hij_or_hik : i = j ∨ i = k := by
    by_cases hij : i = j
    · exact Or.inl hij
    · refine Or.inr (by
        by_contra hik
        exact hd ((hj.2.2 i hij).trans (hk.2.2 i hik).symm))
  rcases hij_or_hik with e | e
  · subst j
    have hz : Along E i q z :=
      ⟨hi.2.1,hj.2.1,fun a ha => (hi.2.2 a ha).symm.trans (hj.2.2 a ha)⟩
    have ek := unique_axis E lin (fun e => bk (congrArg (σ k) e)) hz hk
    subst k
    exact bool_triangle bi bj bk
  · subst k
    have hz : Along E i p z :=
      ⟨hi.1,hk.2.1,fun a ha => (hi.2.2 a ha).trans (hk.2.2 a ha)⟩
    have ej := unique_axis E lin (fun e => bj (congrArg (σ j) e)) hz hj
    subst j
    exact bool_triangle bi bj bk

include lin in
theorem slice_triangle_free (S : (I → C) → Set V)
    (hs : ∀ u a b c, a ∈ S u → b ∈ S u → c ∈ S u →
      (graph E σ).Adj (u,a) (u,b) → (graph E σ).Adj (u,a) (u,c) →
      ¬ (graph E σ).Adj (u,b) (u,c))
    {p q z : (I → C) × V} (hp : p.2 ∈ S p.1) (hq : q.2 ∈ S q.1) (hz : z.2 ∈ S z.1)
    (hpq : (graph E σ).Adj p q) (hpz : (graph E σ).Adj p z) :
    ¬ (graph E σ).Adj q z := by
  intro hqz
  obtain ⟨u,a⟩ := p
  obtain ⟨v,b⟩ := q
  obtain ⟨w,c⟩ := z
  have huv : u = v := triangle_same_layer E σ lin hpq hpz hqz
  have huw : u = w := triangle_same_layer E σ lin hpz hpq hqz.symm
  subst v
  subst w
  exact hs u a b c hp hq hz hpq hpz hqz

end IncLift
```
