```lean
namespace HyperplaneHamming

def Axis {J : Type*} (i : J) (x y : J → Fin 3) : Prop :=
  x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def graph (J B : Type*) : SimpleGraph ((J → Fin 3) × B) where
  Adj x y := ∃ i, Axis i x.1 y.1
  symm := by
    rintro x y ⟨i, h, h'⟩
    exact ⟨i, Ne.symm h, fun j hj => (h' j hj).symm⟩
  loopless := by
    rintro x ⟨i, h, _⟩
    exact h rfl

theorem triangle_axis {J : Type*} {i j k : J} {x y z : J → Fin 3}
    (h : Axis i x y) (u : Axis j x z) (v : Axis k y z) : j = i := by
  by_contra hji
  have hik : i = k := by
    by_contra hik
    exact h.1 ((u.2 i (Ne.symm hji)).trans (v.2 i hik).symm)
  exact u.1 ((h.2 j hji).trans (v.2 j (hik ▸ hji)))

theorem common_word_unique {J : Type*} {x y z w : J → Fin 3} {i j k l m : J}
    (h : Axis i x y) (u : Axis j x z) (v : Axis k y z)
    (u' : Axis l x w) (v' : Axis m y w) : z = w := by
  have hj := triangle_axis h u v
  have hl := triangle_axis h u' v'
  subst j
  subst l
  have hk : k = i := by
    by_contra hk
    have e := v.2 i (Ne.symm hk)
    have g := h.2 k hk
    have f := u.2 k hk
    exact v.1 (g.symm.trans f)
  have hm : m = i := by
    by_contra hm
    exact v'.1 ((h.2 m hm).symm.trans (u'.2 m hm))
  subst k
  subst m
  funext a
  by_cases ha : a = i
  · subst a
    have A := h.1
    have B := u.1
    have C := v.1
    have D := u'.1
    have E := v'.1
    omega
  · exact (u.2 a ha).symm.trans (u'.2 a ha)

theorem clique_obstruction {J B : Type*} {x y z w : (J → Fin 3) × B}
    (hxy : (graph J B).Adj x y) (hxz : (graph J B).Adj x z)
    (hyz : (graph J B).Adj y z) (hxw : (graph J B).Adj x w)
    (hyw : (graph J B).Adj y w) : ¬ (graph J B).Adj z w := by
  obtain ⟨i, h⟩ := hxy
  obtain ⟨j, u⟩ := hxz
  obtain ⟨k, v⟩ := hyz
  obtain ⟨l, u'⟩ := hxw
  obtain ⟨m, v'⟩ := hyw
  have eq := common_word_unique h u v u' v'
  rintro ⟨a, ha⟩
  exact ha.1 (congrFun eq a)

noncomputable def neighborEquiv {J B : Type*} (x : (J → Fin 3) × B) :
    ((Σ i : J, {c : Fin 3 // c ≠ x.1 i}) × B) ≃ (graph J B).neighborSet x := by
  classical
  let f (p : (Σ i : J, {c : Fin 3 // c ≠ x.1 i}) × B) :
      (graph J B).neighborSet x :=
    ⟨(Function.update x.1 p.1.1 p.1.2.val, p.2), p.1.1,
      by simpa using p.1.2.property.symm,
      fun j hj => (Function.update_of_ne hj _ _).symm⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨⟨i,c,hc⟩,b⟩ ⟨⟨j,d,hd⟩,b'⟩ eq
    have e := congrArg (fun s : (graph J B).neighborSet x => s.val.1) eq
    change Function.update x.1 i c = Function.update x.1 j d at e
    have hij : i = j := by
      by_contra hij
      have ei := congrFun e i
      exact hc (by simpa [Function.update_of_ne hij] using ei)
    subst j
    have hcd : c = d := by simpa using congrFun e i
    subst d
    have hb := congrArg (fun s : (graph J B).neighborSet x => s.val.2) eq
    change b = b' at hb
    cases hb
    rfl
  · rintro ⟨⟨y,b⟩,i,hi⟩
    refine ⟨(⟨i, y i, hi.1.symm⟩, b), Subtype.ext (Prod.ext ?_ rfl)⟩
    change Function.update x.1 i (y i) = y
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simpa [Function.update_of_ne hj] using hi.2 j hj

theorem degree_exact {J B : Type*} [Fintype J] [Fintype B] (x : (J → Fin 3) × B)
    [Fintype ((graph J B).neighborSet x)] :
    (graph J B).degree x = Fintype.card J * 2 * Fintype.card B := by
  classical
  change Fintype.card ((graph J B).neighborSet x) = _
  rw [← Fintype.card_congr (neighborEquiv x), Fintype.card_prod, Fintype.card_sigma]
  have hc (i : J) : Fintype.card {c : Fin 3 // c ≠ x.1 i} = 2 := by
    rw [Fintype.card_subtype_compl (fun c : Fin 3 => c = x.1 i)]
    simp
  simp [hc]

end HyperplaneHamming
```
