```lean
namespace IncTwoCover

structure Cover (V L I K : Type) where
  left : I → V
  right : I → V
  key : I → L → K

namespace Cover

variable {V L I K : Type} (T : Cover V L I K)

def Tile (i : I) (k : K) : Set (L × V) :=
  {p | (p.2 = T.left i ∨ p.2 = T.right i) ∧ T.key i p.1 = k}

def Share (p q : L × V) : Prop :=
  ∃ i k, p ∈ T.Tile i k ∧ q ∈ T.Tile i k

def Rigid : Prop :=
  ∀ (i j k : I) (u v w : L), u ≠ v →
    T.key i u = T.key i v → T.key j u = T.key j w → T.key k v = T.key k w →
    i = j ∨ i = k

theorem capture (hr : T.Rigid) {p q z : L × V} {i : I} {k : K}
    (hp : p ∈ T.Tile i k) (hq : q ∈ T.Tile i k) (hne : p.1 ≠ q.1)
    (hx : T.Share p z) (hy : T.Share q z) : z ∈ T.Tile i k := by
  obtain ⟨j,s,hpj,hzj⟩ := hx
  obtain ⟨l,t,hql,hzl⟩ := hy
  rcases hr i j l p.1 q.1 z.1 hne (hp.2.trans hq.2.symm)
      (hpj.2.trans hzj.2.symm) (hql.2.trans hzl.2.symm) with e | e
  · subst j
    exact ⟨hzj.1,(hzj.2.trans hpj.2.symm).trans hp.2⟩
  · subst l
    exact ⟨hzl.1,(hzl.2.trans hql.2.symm).trans hq.2⟩

theorem projected_adj (G : SimpleGraph V) (he : ∀ i, G.Adj (T.left i) (T.right i))
    {p q : L × V} (h : T.Share p q) (hne : p.2 ≠ q.2) : G.Adj p.2 q.2 := by
  obtain ⟨i,k,hp,hq⟩ := h
  rcases hp.1 with h₁ | h₁ <;> rcases hq.1 with h₂ | h₂
  · exact False.elim (hne (h₁.trans h₂.symm))
  · simpa only [h₁,h₂] using he i
  · simpa only [h₁,h₂] using (he i).symm
  · exact False.elim (hne (h₁.trans h₂.symm))

theorem no_quad (hr : T.Rigid) (G : SimpleGraph V)
    (he : ∀ i, G.Adj (T.left i) (T.right i)) (hfree : G.CliqueFree 4)
    (p : Fin 4 → L × V) (hinj : Function.Injective p)
    (hall : ∀ a b, a ≠ b → T.Share (p a) (p b)) :
    ∃ (a b c : Fin 4) (i : I) (k : K), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      p a ∈ T.Tile i k ∧ p b ∈ T.Tile i k ∧ p c ∈ T.Tile i k := by
  classical
  by_cases hs : ∀ a b, (p a).1 = (p b).1
  · exfalso
    let g : Fin 4 ↪ V := ⟨fun a => (p a).2,
      fun {a b} h => hinj (Prod.ext (hs a b) h)⟩
    let S := Finset.univ.map g
    have hc : G.IsNClique 4 S := by
      constructor
      · intro x hx y hy hxy
        obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
        exact T.projected_adj G he (hall a b (fun e => hxy (congrArg g e))) hxy
      · simp [S]
    first | exact hfree S hc | exact hfree hc
  · push_neg at hs
    obtain ⟨a,b,hne⟩ := hs
    have hab : a ≠ b := fun e => hne (congrArg (fun z => (p z).1) e)
    have third : ∀ x y : Fin 4, ∃ z, x ≠ z ∧ y ≠ z := by decide
    obtain ⟨c,hac,hbc⟩ := third a b
    obtain ⟨i,k,hp,hq⟩ := hall a b hab
    exact ⟨a,b,c,i,k,hab,hac,hbc,hp,hq,
      T.capture hr hp hq hne (hall a c hac) (hall b c hbc)⟩

def endpointGraph : SimpleGraph (L × V) where
  Adj p q := T.Share p q ∧ p.2 ≠ q.2
  symm := ⟨by
    rintro p q ⟨⟨i,k,hp,hq⟩,hne⟩
    exact ⟨⟨i,k,hq,hp⟩,hne.symm⟩⟩
  loopless := ⟨fun p h => h.2 rfl⟩

noncomputable def bit (i : I) (p : L × V) : Bool := by
  classical
  exact decide (p.2 = T.left i)

theorem endpoint_signing {p q : L × V} :
    T.endpointGraph.Adj p q ↔
      ∃ i k, p ∈ T.Tile i k ∧ q ∈ T.Tile i k ∧ T.bit i p ≠ T.bit i q := by
  classical
  constructor
  · rintro ⟨⟨i,k,hp,hq⟩,hne⟩
    refine ⟨i,k,hp,hq,?_⟩
    have hiff : ¬ (p.2 = T.left i ↔ q.2 = T.left i) := by
      intro h
      by_cases ep : p.2 = T.left i
      · exact hne (ep.trans (h.mp ep).symm)
      · have eq : q.2 ≠ T.left i := fun e => ep (h.mpr e)
        exact hne ((hp.1.resolve_left ep).trans (hq.1.resolve_left eq).symm)
    simpa [bit] using hiff
  · rintro ⟨i,k,hp,hq,hne⟩
    refine ⟨⟨i,k,hp,hq⟩,fun e => hne ?_⟩
    simp only [bit,e]

end Cover
end IncTwoCover
```
