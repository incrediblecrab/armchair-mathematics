```lean
namespace FracPack

def AtZero {I : Type} (f : (I → Bool) → Bool) (m : ℕ) : Prop :=
  ∃ B : Fin m → Finset I,
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ i, f (flip (fun _ => false) (B i)) ≠ f (fun _ => false)

def Ach (v m : ℕ) : Prop :=
  ∃ n : ℕ, ∃ f : (Fin n → Bool) → Bool,
    f (fun _ => false) = false ∧ sensitivity f ≤ v ∧ AtZero f m

theorem atZero_le {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    {m : ℕ} (h : AtZero f m) : m ≤ blockSensitivity f := by
  classical
  obtain ⟨B, sep, hit⟩ := h
  have ne (i : Fin m) : (B i).Nonempty := by
    by_contra! hh
    have hh' : B i = ∅ := by simpa using hh
    apply hit i
    congr 1
    funext a
    simp [hh', flip]
  have inj : Function.Injective B := by
    intro i j he
    by_contra hne
    obtain ⟨a,ha⟩ := ne i
    exact Finset.disjoint_left.mp (sep i j hne) ha (he ▸ ha)
  let T := Finset.univ.image B
  have ok : (∀ A ∈ T, ∀ D ∈ T, A ≠ D → Disjoint A D) ∧
      (∀ D ∈ T, D.Nonempty ∧ f (flip (fun _ => false) D) ≠ f (fun _ => false)) := by
    constructor
    · intro A hA D hD hn
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hD
      exact sep i j (fun e => hn (congrArg B e))
    · intro D hD
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hD
      exact ⟨ne i, hit i⟩
  have card : T.card = m := by simp [T,Finset.card_image_of_injective _ inj]
  apply le_trans _ (Finset.le_sup (f := blockSensitivityAt f)
    (Finset.mem_univ (fun _ => false)))
  unfold blockSensitivityAt
  have aux := Finset.le_sup (s := Finset.univ)
    (f := fun blocks : Finset (Finset I) =>
      if (∀ A ∈ blocks, ∀ D ∈ blocks, A ≠ D → Disjoint A D) ∧
          (∀ D ∈ blocks, D.Nonempty ∧ f (flip (fun _ => false) D) ≠ f (fun _ => false))
      then blocks.card else 0) (Finset.mem_univ T)
  simpa only [if_pos ok,card] using aux

theorem ach_of_finite {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    {v m : ℕ} (h0 : f (fun _ => false) = false)
    (hv : sensitivity f ≤ v) (hm : AtZero f m) : Ach v m := by
  classical
  let e := Fintype.equivFin I
  let g (z : Fin (Fintype.card I) → Bool) := f (z ∘ e)
  have transport (z : Fin (Fintype.card I) → Bool) (D : Finset I) :
      flip z (D.map e.toEmbedding) ∘ e = flip (z ∘ e) D := by
    funext a
    simp [flip,Function.comp_def]
  refine ⟨Fintype.card I,g,h0,?_,?_⟩
  · unfold sensitivity
    apply Finset.sup_le
    intro z _
    let U := Finset.univ.filter fun i => f (flip (z ∘ e) {i}) ≠ f (z ∘ e)
    have inc : (Finset.univ.filter fun j => g (flip z {j}) ≠ g z) ⊆
        U.map e.toEmbedding := by
      intro j hj
      obtain ⟨i,rfl⟩ := e.surjective j
      apply Finset.mem_map.mpr
      refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      have hh := (Finset.mem_filter.mp hj).2
      have tr := transport z {i}
      simp only [Finset.map_singleton,Equiv.toEmbedding_apply] at tr
      change f (flip z {e i} ∘ e) ≠ f (z ∘ e) at hh
      rwa [tr] at hh
    exact (Finset.card_le_card inc).trans (by
      rw [Finset.card_map]
      exact (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ (z ∘ e))).trans hv)
  · obtain ⟨B,sep,hit⟩ := hm
    refine ⟨fun i => (B i).map e.toEmbedding,?_,?_⟩
    · intro i j hn
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨q,hq,eq⟩ := Finset.mem_map.mp hb
      exact Finset.disjoint_left.mp (sep i j hn) hp (e.injective eq ▸ hq)
    · intro i
      unfold g
      rw [transport]
      exact hit i

theorem ach_start (m : ℕ) : Ach m m := by
  classical
  let f (z : Fin m → Bool) := decide (∃ i, z i = true)
  refine ⟨m,f,by simp [f],?_,fun i => {i},?_,?_⟩
  · unfold sensitivity
    apply Finset.sup_le
    intro z _
    unfold sensitivityAt
    simpa using Finset.card_le_univ
      (Finset.univ.filter fun i => f (flip z {i}) ≠ f z)
  · intro i j hn
    simpa using hn
  · intro i
    have hh : ∃ j, flip (fun _ : Fin m => false) {i} j = true :=
      ⟨i,by simp [flip]⟩
    simp [f,hh]

end FracPack
```
