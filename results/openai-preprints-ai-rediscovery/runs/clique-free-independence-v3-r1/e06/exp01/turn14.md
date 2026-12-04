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
    constructor
    intro x y h
    cases x <;> cases y <;> simp only [relation] at *
    all_goals first | assumption | exact ⟨h.1.symm, Ne.symm h.2⟩
  loopless := by
    constructor
    intro x
    cases x <;> simp [relation]

def lineThrough (u : F × F) (s : F) (a : Bool) : F × F × Bool :=
  (s, u.2 - s * u.1, a)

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

variable [Fintype F] {I : Finset (Vertex F)}

theorem full_addr
    (hi : (graph F).IsIndepSet (I : Set (Vertex F)))
    (hsize : I.card = (Fintype.card F)^2) (shift : F) (u : F × F) :
    ∃ x ∈ I, addr shift x = u := by
  classical
  have hinj : Set.InjOn (addr shift) (I : Set (Vertex F)) := by
    intro x hx y hy he
    rcases addr_collision shift he with h | h
    · exact h
    · exact False.elim (hi hx hy ((graph F).ne_of_adj h) h)
  have hall : I.image (addr shift) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hsize]
    simp [pow_two]
  exact Finset.mem_image.mp (hall ▸ Finset.mem_univ u)

theorem all_slopes_of_missing
    (hi : (graph F).IsIndepSet (I : Set (Vertex F)))
    (hsize : I.card = (Fintype.card F)^2) (u : F × F) (hu : Sum.inl u ∉ I) (s : F) :
    ∃ a : Bool, Sum.inr (lineThrough u s a) ∈ I := by
  obtain ⟨x, hx, he⟩ := full_addr hi hsize (u.1-s) u
  cases x with
  | inl v =>
    change v = u at he
    exact False.elim (hu (he ▸ hx))
  | inr l =>
    obtain ⟨j,w,a⟩ := l
    have he₁ : j + (u.1-s) = u.1 := congrArg Prod.fst he
    have he₂ : j*(j+(u.1-s)) + w = u.2 := congrArg Prod.snd he
    have hjs : j = s := by linear_combination he₁
    rw [he₁, hjs] at he₂
    have hw : w = u.2-s*u.1 := by linear_combination he₂
    rw [hjs, hw] at hx
    exact ⟨a, hx⟩

theorem point_forces_other_column
    (hi : (graph F).IsIndepSet (I : Set (Vertex F)))
    (hsize : I.card = (Fintype.card F)^2) {u v : F × F}
    (hne : u.1 ≠ v.1) (hu : Sum.inl u ∈ I) : Sum.inl v ∈ I := by
  by_contra hv
  let s := (u.2-v.2)/(u.1-v.1)
  obtain ⟨a, ha⟩ := all_slopes_of_missing hi hsize v hv s
  have hs : s*(u.1-v.1) = u.2-v.2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  have hadj : (graph F).Adj (.inl u) (.inr (lineThrough v s a)) := by
    change u.2 = s*u.1 + (v.2-s*v.1)
    linear_combination -hs
  exact hi hu ha ((graph F).ne_of_adj hadj) hadj

theorem full_phase_purity
    (hi : (graph F).IsIndepSet (I : Set (Vertex F)))
    (hsize : I.card = (Fintype.card F)^2) :
    (∀ u : F × F, Sum.inl u ∈ I) ∨ (∀ u : F × F, Sum.inl u ∉ I) := by
  classical
  by_cases hex : ∃ u : F × F, Sum.inl u ∈ I
  · obtain ⟨u, hu⟩ := hex
    left
    intro v
    by_cases h : u.1 = v.1
    · let z : F × F := (u.1+1, u.2)
      have hn : u.1 ≠ z.1 := by
        change u.1 ≠ u.1+1
        intro he
        exact one_ne_zero (by linear_combination -he)
      have hz := point_forces_other_column hi hsize hn hu
      exact point_forces_other_column hi hsize (u := z) (v := v)
        (by rw [← h]; exact Ne.symm hn) hz
    · exact point_forces_other_column hi hsize h hu
  · exact Or.inr (fun u hu => hex ⟨u, hu⟩)

theorem full_line_phase
    (hi : (graph F).IsIndepSet (I : Set (Vertex F)))
    (hsize : I.card = (Fintype.card F)^2)
    (hp : ∀ u : F × F, Sum.inl u ∉ I) :
    ∃ sign : F → Bool, ∀ s t : F, ∀ a : Bool, Sum.inr (s,t,a) ∈ I ↔ a = sign s := by
  classical
  have ht : ∀ s t : F, ∃ a : Bool, Sum.inr (s,t,a) ∈ I := by
    intro s t
    simpa [lineThrough] using all_slopes_of_missing hi hsize (0,t) (hp _) s
  choose sign hsign using fun s => ht s 0
  have uniqueSign {s t : F} {a : Bool} (ha : Sum.inr (s,t,a) ∈ I) : a = sign s := by
    by_contra hn
    have hedge : (graph F).Adj (.inr (s,t,a)) (.inr (s,0,sign s)) := ⟨rfl, hn⟩
    exact hi ha (hsign s) ((graph F).ne_of_adj hedge) hedge
  refine ⟨sign, fun s t a => ⟨uniqueSign, ?_⟩⟩
  intro he
  obtain ⟨a', ha'⟩ := ht s t
  rwa [he, ← uniqueSign ha']

end AffineExchange
```
