```lean
namespace Problem
namespace InsertionRefit

def reach {V : Type} (r : V → V → Prop) (i j : V) : Prop :=
  r i j ∨ ∃ k, r i k ∧ r k j

def insertArc {V : Type} (r : V → V → Prop) (u v i j : V) : Prop :=
  r i j ∨ i = u ∧ j = v

noncomputable def bit (p : Prop) : ℚ := by
  classical
  exact if p then 1 else 0

theorem insert_oriented {V : Type} {r : V → V → Prop} (hr : IsOriented r)
    {u v : V} (hne : u ≠ v) (hvu : ¬ r v u) : IsOriented (insertArc r u v) := by
  constructor
  · rintro i (h | ⟨ha,hb⟩)
    · exact hr.loopless i h
    · exact hne (ha.symm.trans hb)
  · intro i j hij hji
    rcases hij with hij | ⟨ha,hb⟩ <;> rcases hji with hji | ⟨hc,hd⟩
    · exact hr.asymmetric hij hji
    · exact hvu (by simpa only [hc,hd] using hij)
    · exact hvu (by simpa only [ha,hb] using hji)
    · exact hne (ha.symm.trans hd)

theorem reach_insert {V : Type} {r : V → V → Prop} {u v : V} (hne : u ≠ v)
    (i j : V) :
    reach (insertArc r u v) i j ↔ reach r i j ∨ (i = u ∧ j = v) ∨
      (i = u ∧ r v j) ∨ (r i u ∧ j = v) := by
  constructor
  · rintro ((h | h) | ⟨k,hik,hkj⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · rcases hik with hi | ⟨ha,hb⟩ <;> rcases hkj with hj | ⟨hc,hd⟩
      · exact Or.inl (Or.inr ⟨k,hi,hj⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hc ▸ hi,hd⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨ha,hb ▸ hj⟩))
      · exact (hne (hc.symm.trans hb)).elim
  · rintro ((h | ⟨k,hi,hj⟩) | hd | ⟨ha,hj⟩ | ⟨hi,hb⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨k,Or.inl hi,Or.inl hj⟩
    · exact Or.inl (Or.inr hd)
    · exact Or.inr ⟨v,Or.inr ⟨ha,rfl⟩,Or.inl hj⟩
    · exact Or.inr ⟨u,Or.inl hi,Or.inr ⟨rfl,hb⟩⟩

theorem coeff_eq {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) (i j : V) :
    CloneFloor.coeff r i j = 2 * bit (r i j) - bit (reach r i j) := by
  classical
  by_cases ha : r i j
  · simp [CloneFloor.coeff, signedNeighbor, firstNeighbors, secondNeighbors, reach, bit, ha]
    <;> norm_num
  by_cases hp : ∃ k, r i k ∧ r k j
  · have hn : j ≠ i := by
      rintro rfl
      obtain ⟨k,hk,hk'⟩ := hp
      exact hr.asymmetric hk hk'
    simp [CloneFloor.coeff, signedNeighbor, firstNeighbors, secondNeighbors, reach, bit,
      ha, hp, hn]
  · simp [CloneFloor.coeff, signedNeighbor, firstNeighbors, secondNeighbors, reach, bit,
      ha, hp]

theorem coeff_insert {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) {u v : V} (hne : u ≠ v) (huv : ¬ r u v) (hvu : ¬ r v u)
    (i j : V) :
    CloneFloor.coeff (insertArc r u v) i j = CloneFloor.coeff r i j +
      bit (i = u) * ((1 + bit (reach r u v)) * bit (j = v) -
        bit (r v j ∧ ¬ reach r u j)) -
      bit (r i u ∧ ¬ reach r i v) * bit (j = v) := by
  classical
  rw [coeff_eq (insert_oriented hr hne hvu), coeff_eq hr]
  simp only [reach_insert hne, insertArc]
  by_cases hi : i = u <;> by_cases hj : j = v
  · subst i; subst j
    simp [bit, huv, hr.loopless] <;> ring
  · subst i
    by_cases h : reach r u j <;> by_cases hv : r v j <;>
      simp [bit, hj, h, hv, hr.loopless] <;> ring
  · subst j
    by_cases h : reach r i v <;> by_cases hu : r i u <;>
      simp [bit, hi, h, hu, hr.loopless] <;> ring
  · simp [bit, hi, hj]

def small (b t k h c : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![1 + c*b - k, h - c*t; b, 1 - t]

def den (b t k h c : ℚ) : ℚ := (1-k)*(1-t) + b*(c-h)
def adjTop (t h c p q : ℚ) : ℚ := (c-h)*p - (1-t)*q
def adjBot (b k p q : ℚ) : ℚ := (1-k)*p + b*q

theorem small_det (b t k h c : ℚ) :
    (small b t k h c).det = den b t k h c := by
  rw [Matrix.det_fin_two]
  simp [small, den] <;> ring

theorem adj_equations (b t k h c p q : ℚ) :
    let D := den b t k h c
    let E := adjTop t h c p q
    let T := adjBot b k p q
    (1+c*b-k)*E + (h-c*t)*T = D*(c*p-q) ∧
    b*E + (1-t)*T = D*p ∧
    D*p - b*E + t*T = T ∧
    adjBot b k b k = b := by
  dsimp [den, adjTop, adjBot]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

end InsertionRefit
end Problem
```
