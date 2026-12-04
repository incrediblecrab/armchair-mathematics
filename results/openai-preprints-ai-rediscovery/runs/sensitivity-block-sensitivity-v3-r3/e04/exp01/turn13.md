```lean
namespace WeightedAmp

noncomputable def compose {I J : Type} (g : (I → Bool) → Bool)
    (f : (J → Bool) → Bool) (x : I × J → Bool) : Bool :=
  g (fun i => f (fun j => x (i,j)))

structure ZeroPack {I : Type} (f : (I → Bool) → Bool) (T : Type) where
  B : T → Finset I
  base : f (fun _ => false) = false
  edge : ∀ t, f (flip (fun _ => false) (B t)) = true
  apart : ∀ s t, s ≠ t → Disjoint (B s) (B t)

namespace ZeroPack

variable {I J S T : Type} {g : (I → Bool) → Bool} {f : (J → Bool) → Bool}

theorem nonempty (p : ZeroPack g S) (s : S) : (p.B s).Nonempty := by
  classical
  by_contra! h
  have he := p.edge s
  simp [h, flip, p.base] at he

noncomputable def prod (p : ZeroPack g S) (q : ZeroPack f T) :
    ZeroPack (compose g f) (S × T) where
  B := fun st => p.B st.1 ×ˢ q.B st.2
  base := by simp [compose, q.base, p.base]
  edge := by
    rintro ⟨s,t⟩
    change g _ = true
    convert p.edge s using 1
    funext i
    by_cases h : i ∈ p.B s
    · have hrow : (fun j => flip (fun _ => false) (p.B s ×ˢ q.B t) (i,j)) =
          flip (fun _ => false) (q.B t) := by
        funext j
        simp [flip, h]
      simp [hrow, q.edge, flip, h]
    · have hrow : (fun j => flip (fun _ => false) (p.B s ×ˢ q.B t) (i,j)) =
          fun _ => false := by
        funext j
        simp [flip, h]
      simp [hrow, q.base, flip, h]
  apart := by
    rintro ⟨a,b⟩ ⟨c,d⟩ hn
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ h₁ h₂
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h₁
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp h₂
    by_cases h : a = c
    · exact Finset.disjoint_left.mp (q.apart b d (fun e => hn (Prod.ext h e))) hb hd
    · exact Finset.disjoint_left.mp (p.apart a c h) ha hc

theorem lower [Fintype I] [Fintype S] (p : ZeroPack g S) :
    Fintype.card S ≤ blockSensitivity g := by
  classical
  let bs := Finset.univ.image p.B
  have mem (A : Finset I) : A ∈ bs ↔ ∃ t, p.B t = A := by simp [bs]
  have inj : Function.Injective p.B := by
    intro s t e
    by_contra hn
    obtain ⟨a,hs⟩ := p.nonempty s
    exact Finset.disjoint_left.mp (p.apart s t hn) hs (e ▸ hs)
  have hc : bs.card = Fintype.card S := by simp [bs, Finset.card_image_of_injective _ inj]
  have dis : ∀ A ∈ bs, ∀ B ∈ bs, A ≠ B → Disjoint A B := by
    intro A hA B hB hn
    obtain ⟨s,rfl⟩ := (mem A).mp hA
    obtain ⟨t,rfl⟩ := (mem B).mp hB
    exact p.apart s t (fun h => hn (congrArg _ h))
  have sens : ∀ B ∈ bs, B.Nonempty ∧ g (flip (fun _ => false) B) ≠ g (fun _ => false) := by
    intro B hB
    obtain ⟨t,rfl⟩ := (mem B).mp hB
    simp [p.nonempty, p.edge, p.base]
  calc
    _ = bs.card := hc.symm
    _ ≤ blockSensitivityAt g (fun _ => false) := by
      unfold blockSensitivityAt
      exact le_trans (by simp [dis, sens] : bs.card ≤
        (if (∀ A ∈ bs, ∀ B ∈ bs, A ≠ B → Disjoint A B) ∧
          (∀ B ∈ bs, B.Nonempty ∧ g (flip (fun _ => false) B) ≠ g (fun _ => false))
        then bs.card else 0)) (Finset.le_sup (Finset.mem_univ bs))
    _ ≤ _ := Finset.le_sup (f := blockSensitivityAt g) (Finset.mem_univ _)

noncomputable def transport (p : ZeroPack g S) (e : I ≃ J) :
    ZeroPack (fun y : J → Bool => g (y ∘ e)) S where
  B := fun t => (p.B t).map e.toEmbedding
  base := p.base
  edge := by
    intro t
    convert p.edge t using 1
    funext i
    simp [Function.comp_def, flip]
  apart := by
    intro s t hn
    exact Finset.disjoint_map.mpr (p.apart s t hn)

end ZeroPack

theorem transport_local {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (g : (I → Bool) → Bool) (y : J → Bool) :
    sensitivityAt (fun z : J → Bool => g (z ∘ e)) y = sensitivityAt g (y ∘ e) := by
  classical
  let ds := Finset.univ.filter fun i => g (flip (y ∘ e) {i}) ≠ g (y ∘ e)
  have eq (i : I) : flip y {e i} ∘ e = flip (y ∘ e) {i} := by
    funext k
    simp [Function.comp_def, flip]
  have sites : (Finset.univ.filter fun j => g (flip y {j} ∘ e) ≠ g (y ∘ e)) =
      ds.map e.toEmbedding := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp [ds, eq]
  unfold sensitivityAt
  rw [sites, Finset.card_map]

end WeightedAmp
```
