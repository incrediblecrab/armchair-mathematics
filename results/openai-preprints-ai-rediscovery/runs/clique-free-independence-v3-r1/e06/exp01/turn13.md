```lean
namespace AffineExchange

abbrev Vertex (F : Type*) := (F × F) ⊕ (F × F × Bool)

variable {F : Type*} [Field F]

def incidence (u : F × F) (l : F × F × Bool) : Prop :=
  u.2 = l.1 * u.1 + l.2.1

def relation : Vertex F → Vertex F → Prop
  | .inl _, .inl _ => False
  | .inl u, .inr l => incidence u l
  | .inr l, .inl u => incidence u l
  | .inr k, .inr l => k.1 = l.1 ∧ k.2.2 ≠ l.2.2

def graph (F : Type*) [Field F] : SimpleGraph (Vertex F) where
  Adj := relation
  symm := by
    first | constructor; intro x y h | intro x y h
    cases x <;> cases y <;> simp only [relation] at *
    all_goals first | assumption | exact ⟨h.1.symm, Ne.symm h.2⟩
  loopless := by
    first | constructor; intro x | intro x
    cases x <;> simp [relation]

def color : Vertex F → Option Bool
  | .inl _ => none
  | .inr l => some l.2.2

theorem color_ne {x y : Vertex F} (h : (graph F).Adj x y) : color x ≠ color y := by
  change relation x y at h
  cases x <;> cases y <;> simp_all [relation, color]

theorem cliqueFree : (graph F).CliqueFree 4 := by
  classical
  intro s hs
  have hh : Set.InjOn (color : Vertex F → Option Bool) (s : Set (Vertex F)) := by
    intro x hx y hy he
    by_contra hn
    exact color_ne (hs.1 hx hy hn) he
  have hc := Finset.card_image_of_injOn hh
  have hle := Finset.card_le_univ (s.image color)
  rw [hc, hs.2] at hle
  simpa using hle

def lineThrough (u : F × F) (s : F) (a : Bool) : F × F × Bool :=
  (s, u.2 - s * u.1, a)

theorem lineThrough_iff (u : F × F) (l : F × F × Bool) :
    incidence u l ↔ lineThrough u l.1 l.2.2 = l := by
  obtain ⟨s,t,a⟩ := l
  simp only [incidence, lineThrough, Prod.mk.injEq, true_and, and_true]
  constructor <;> intro h <;> linear_combination h

theorem two_point_one_slope {u v : F × F} (hne : v ≠ u) {l k : F × F × Bool}
    (hu : incidence u l) (hv : incidence v l)
    (hu' : incidence u k) (hv' : incidence v k) :
    l.1 = k.1 ∧ l.2.1 = k.2.1 := by
  unfold incidence at *
  have hx : u.1 ≠ v.1 := by
    intro he
    apply hne
    exact Prod.ext he.symm (by rw [hv, hu, he])
  have he : (l.1-k.1)*(u.1-v.1) = 0 := by
    linear_combination -hu + hv + hu' - hv'
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hx))
  exact ⟨hs, by rw [hs] at hu; linear_combination hu' - hu⟩

def addr (shift : F) : Vertex F → F × F
  | .inl u => u
  | .inr l => (l.1 + shift, l.1 * (l.1 + shift) + l.2.1)

theorem addr_collision {x y : Vertex F} (shift : F) (he : addr shift x = addr shift y) :
    x = y ∨ (graph F).Adj x y := by
  cases x with
  | inl u =>
    cases y with
    | inl v => exact Or.inl (congrArg Sum.inl he)
    | inr k => exact Or.inr (by change incidence u k; rw [show u = _ from he]; rfl)
  | inr l =>
    cases y with
    | inl u => exact Or.inr (by change incidence u l; rw [← show _ = u from he]; rfl)
    | inr k =>
      obtain ⟨s,t,a⟩ := l
      obtain ⟨j,w,b⟩ := k
      simp only [addr, Prod.mk.injEq, add_left_inj] at he
      obtain ⟨rfl, ht⟩ := he
      have htw : t = w := by simpa using ht
      subst w
      by_cases h : a = b
      · subst b; exact Or.inl rfl
      · exact Or.inr ⟨rfl, h⟩

theorem indep_card_bound [Fintype F] {I : Finset (Vertex F)}
    (hi : (graph F).IsIndepSet (I : Set (Vertex F))) :
    I.card ≤ (Fintype.card F)^2 := by
  classical
  have hh : Set.InjOn (addr (0:F)) (I : Set (Vertex F)) := by
    intro x hx y hy he
    rcases addr_collision 0 he with h | h
    · exact h
    · exact False.elim (hi hx hy ((graph F).ne_of_adj h) h)
  have hc := Finset.card_image_of_injOn hh
  have hle := Finset.card_le_univ (I.image (addr (0:F)))
  rw [hc] at hle
  simpa [pow_two] using hle

end AffineExchange
#check SimpleGraph.card_neighborSet_eq_degree
#check SimpleGraph.IsRegularOfDegree
#check Finset.card_eq_iff_eq_univ
#check Finset.eq_univ_of_card
```
