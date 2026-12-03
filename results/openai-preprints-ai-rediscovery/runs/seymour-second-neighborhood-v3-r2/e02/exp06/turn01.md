```lean
namespace ModuleReduction

def Two {V : Type} (r : V → V → Prop) (x z : V) : Prop :=
  ¬ r x z ∧ ∃ y, r x y ∧ r y z

theorem two_diag {V : Type} {r : V → V → Prop} (hr : IsOriented r) (x : V) :
    ¬ Two r x x := by
  rintro ⟨_, y, hxy, hyx⟩
  exact hr.asymmetric hxy hyx

theorem two_mem {V : Type} [Fintype V] {r : V → V → Prop} (hr : IsOriented r)
    (x z : V) : z ∈ secondNeighbors r x ↔ Two r x z := by
  rw [template_mem_secondNeighbors]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    exact two_diag hr _ h

structure Projection {V Q : Type} (r : V → V → Prop) (s : Q → Q → Prop)
    (p : V → Q) : Prop where
  onto : Function.Surjective p
  cross : ∀ {x z}, p x ≠ p z → (r x z ↔ s (p x) (p z))

abbrev Fiber {V Q : Type} (p : V → Q) (i : Q) := {x : V // p x = i}

def fiberRel {V Q : Type} (r : V → V → Prop) (p : V → Q) (i : Q)
    (x z : Fiber p i) : Prop := r x.val z.val

theorem fiber_oriented {V Q : Type} {r : V → V → Prop} (hr : IsOriented r)
    (p : V → Q) (i : Q) : IsOriented (fiberRel r p i) :=
  ⟨fun x => hr.loopless x.val, fun {_ _} h => hr.asymmetric h⟩

theorem two_cross {V Q : Type} {r : V → V → Prop} {s : Q → Q → Prop}
    {p : V → Q} (D : Projection r s p) (hs : IsOriented s)
    {x z : V} (hxz : p x ≠ p z) : Two r x z ↔ Two s (p x) (p z) := by
  have ne {i j : Q} (h : s i j) : i ≠ j := by
    rintro rfl
    exact hs.loopless _ h
  constructor
  · rintro ⟨hn, y, hxy, hyz⟩
    have hns : ¬ s (p x) (p z) := fun h => hn ((D.cross hxz).2 h)
    by_cases h : p x = p y
    · have h' : p y ≠ p z := by simpa only [← h] using hxz
      have e := (D.cross h').1 hyz
      exact False.elim (hns (by simpa only [← h] using e))
    by_cases h' : p y = p z
    · have e := (D.cross h).1 hxy
      exact False.elim (hns (by simpa only [h'] using e))
    exact ⟨hns, p y, (D.cross h).1 hxy, (D.cross h').1 hyz⟩
  · rintro ⟨hn, j, hxj, hjz⟩
    obtain ⟨y, rfl⟩ := D.onto j
    exact ⟨fun h => hn ((D.cross hxz).1 h), y,
      (D.cross (ne hxj)).2 hxj, (D.cross (ne hjz)).2 hjz⟩

theorem two_fiber {V Q : Type} {r : V → V → Prop} {s : Q → Q → Prop}
    {p : V → Q} (D : Projection r s p) (hs : IsOriented s) (i : Q)
    (x z : Fiber p i) :
    Two r x.val z.val ↔ Two (fiberRel r p i) x z := by
  constructor
  · rintro ⟨hn, y, hxy, hyz⟩
    by_cases hy : p y = i
    · exact ⟨hn, ⟨y, hy⟩, hxy, hyz⟩
    · have hx : p x.val ≠ p y := by simpa only [x.property] using hy.symm
      have hz : p y ≠ p z.val := by simpa only [z.property] using hy
      have h₁ := (D.cross hx).1 hxy
      have h₂ := (D.cross hz).1 hyz
      rw [x.property] at h₁
      rw [z.property] at h₂
      exact False.elim (hs.asymmetric h₁ h₂)
  · rintro ⟨hn, y, hxy, hyz⟩
    exact ⟨hn, y.val, hxy, hyz⟩

noncomputable def coeff {V : Type} (r : V → V → Prop) (x z : V) : ℤ := by
  classical
  exact if r x z then 1 else if Two r x z then -1 else 0

noncomputable def gap {V : Type} [Fintype V] (r : V → V → Prop) (w : V → ℕ)
    (x : V) : ℤ := ∑ z, coeff r x z * (w z : ℤ)

theorem coeff_self {Q : Type} {s : Q → Q → Prop} (hs : IsOriented s) (i : Q) :
    coeff s i i = 0 := by
  classical
  simp [coeff, hs.loopless i, two_diag hs i]

theorem coeff_cross {V Q : Type} {r : V → V → Prop} {s : Q → Q → Prop}
    {p : V → Q} (D : Projection r s p) (hs : IsOriented s)
    {x z : V} (h : p x ≠ p z) : coeff r x z = coeff s (p x) (p z) := by
  classical
  simp only [coeff, D.cross h, two_cross D hs h]

theorem coeff_fiber {V Q : Type} {r : V → V → Prop} {s : Q → Q → Prop}
    {p : V → Q} (D : Projection r s p) (hs : IsOriented s) (i : Q)
    (x z : Fiber p i) : coeff r x.val z.val = coeff (fiberRel r p i) x z := by
  classical
  simp only [coeff, two_fiber D hs i x z, fiberRel]

#check Equiv.sigmaFiberEquiv
#check Equiv.sum_comp
#check Fintype.sum_sigma
#check Finset.sum_fiberwise
#check Fintype.card_lt_of_injective_not_surjective

end ModuleReduction
```
