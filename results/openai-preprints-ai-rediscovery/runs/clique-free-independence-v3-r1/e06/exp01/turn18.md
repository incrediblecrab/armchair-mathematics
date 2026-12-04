```lean
namespace AffineExchange

abbrev Vertex (F : Type*) := (F × F) ⊕ (F × F × Bool)
variable {F : Type*} [Field F] [Fintype F]

def onLine (u l : F × F) : Prop := u.2 = l.1*u.1 + l.2

def through (u : F × F) (s : F) : F × F := (s, u.2-s*u.1)

theorem through_inj (u : F × F) : Function.Injective (through u) :=
  fun _ _ he => congrArg Prod.fst he

theorem on_through (u : F × F) (s : F) : onLine u (through u s) := by
  change u.2 = s*u.1 + (u.2-s*u.1)
  ring

theorem through_of_on {u l : F × F} (h : onLine u l) : through u l.1 = l := by
  apply Prod.ext rfl
  change u.2-l.1*u.1 = l.2
  change u.2 = l.1*u.1+l.2 at h
  linear_combination h

theorem unique_common_line {u v l k : F × F} (hne : v ≠ u)
    (hu : onLine u l) (hv : onLine v l) (hu' : onLine u k) (hv' : onLine v k) :
    l = k := by
  unfold onLine at *
  have hx : u.1 ≠ v.1 := by
    intro he
    exact hne (Prod.ext he.symm (by rw [hv, hu, he]))
  have he : (l.1-k.1)*(u.1-v.1) = 0 := by
    linear_combination -hu + hv + hu' - hv'
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hx))
  exact Prod.ext hs (by rw [hs] at hu; linear_combination hu' - hu)

noncomputable def flag (u l : F × F) : ℝ := by
  classical
  exact if onLine u l then 1 else 0

noncomputable def incident (u : F × F) (L : Finset (F × F)) : Finset (F × F) := by
  classical
  exact L.filter (onLine u)

theorem mem_incident {u l : F × F} {L : Finset (F × F)} :
    l ∈ incident u L ↔ l ∈ L ∧ onLine u l := by
  classical
  simp only [incident, Finset.mem_filter]

theorem row_sum (u : F × F) (L : Finset (F × F)) :
    ∑ l ∈ L, flag u l = ((incident u L).card : ℝ) := by
  classical
  simpa only [flag, incident] using
    (Finset.sum_boole (R := ℝ) (onLine u) L)

theorem row_sum_univ (u : F × F) :
    ∑ l : F × F, flag u l = (Fintype.card F : ℝ) := by
  classical
  rw [row_sum]
  have he : incident u Finset.univ = Finset.univ.image (through u) := by
    ext l
    constructor
    · intro h
      exact Finset.mem_image.mpr
        ⟨l.1, Finset.mem_univ _, through_of_on (mem_incident.mp h).2⟩
    · intro h
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
      exact mem_incident.mpr ⟨Finset.mem_univ _, on_through u s⟩
  rw [he, Finset.card_image_of_injective _ (through_inj u), Finset.card_univ]

theorem pair_sum_le {u v : F × F} (hne : v ≠ u) (L : Finset (F × F)) :
    ∑ l ∈ L, flag u l * flag v l ≤ 1 := by
  classical
  let K := L.filter (fun l => onLine u l ∧ onLine v l)
  have he : ∑ l ∈ L, flag u l * flag v l = (K.card : ℝ) := by
    calc
      _ = ∑ l ∈ L, (if onLine u l ∧ onLine v l then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases a : onLine u l <;> by_cases b : onLine v l <;> simp [flag,a,b]
      _ = _ := Finset.sum_boole _ _
  rw [he]
  have hcard : K.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro l hl k hk
    have hl' := (Finset.mem_filter.mp hl).2
    have hk' := (Finset.mem_filter.mp hk).2
    exact unique_common_line hne hl'.1 hl'.2 hk'.1 hk'.2
  exact_mod_cast hcard

def marked (sign : F → Bool) (l : F × F) : Vertex F :=
  .inr (l.1, l.2, sign l.1)

noncomputable def linesOn (W : Finset (Vertex F)) (sign : F → Bool) : Finset (F × F) := by
  classical
  exact Finset.univ.filter (fun l => marked sign l ∈ W)

noncomputable def hitLines (T L : Finset (F × F)) : Finset (F × F) := by
  classical
  exact L.filter (fun l => ∃ u ∈ T, u.2 = l.1*u.1+l.2)

noncomputable def guarded (W : Finset (Vertex F)) (u : F × F) : Finset F := by
  classical
  exact Finset.univ.filter (fun s => ∀ a : Bool, Sum.inr (s, u.2-s*u.1, a) ∈ W)

theorem guarded_row_le {W : Finset (Vertex F)} {T : Finset (F × F)} {u : F × F}
    (hu : u ∈ T) (sign : F → Bool) :
    ((guarded W u).card : ℝ) ≤
      ∑ l ∈ hitLines T (linesOn W sign), flag u l := by
  classical
  rw [row_sum]
  have hsub : (guarded W u).image (through u) ⊆
      incident u (hitLines T (linesOn W sign)) := by
    intro l hl
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hl
    have hsg : ∀ a : Bool, Sum.inr (s, u.2-s*u.1, a) ∈ W :=
      (Finset.mem_filter.mp hs).2
    have ha := on_through u s
    apply mem_incident.mpr
    refine ⟨Finset.mem_filter.mpr ⟨?_, u, hu, ha⟩, ha⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsg (sign s)⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (through_inj u)] at hc
  exact_mod_cast hc

end AffineExchange
```
