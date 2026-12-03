```lean
namespace SepWidth

variable {I T : Type} [Fintype I]

theorem pack_le {f : (I → Bool) → Bool} {x : I → Bool} (G : Finset (Finset I))
    (hd : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B)
    (hh : ∀ B ∈ G, B.Nonempty ∧ f (flip x B) ≠ f x) :
    G.card ≤ blockSensitivityAt f x := by
  classical
  unfold blockSensitivityAt
  apply Finset.le_sup_of_le (Finset.mem_univ G)
  rw [if_pos ⟨hd, hh⟩]

theorem count_witnesses [Fintype T] {f : (I → Bool) → Bool} {x : I → Bool}
    (S : T → Finset I) (hd : ∀ ⦃a b⦄, a ≠ b → Disjoint (S a) (S b))
    (hh : ∀ a, (S a).Nonempty ∧ f (flip x (S a)) ≠ f x) :
    Fintype.card T ≤ blockSensitivityAt f x := by
  classical
  have inj : Function.Injective S := by
    intro a b he
    by_contra hn
    obtain ⟨i, hi⟩ := (hh a).1
    exact Finset.disjoint_left.mp (hd hn) hi (he ▸ hi)
  let G := Finset.univ.image S
  have hc : G.card = Fintype.card T := by
    simpa [G] using Finset.card_image_of_injective (Finset.univ : Finset T) inj
  rw [← hc]
  apply pack_le
  · intro A hA B hB hn
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
    exact hd (fun e => hn (congrArg S e))
  · intro B hB
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hB
    exact hh a

theorem singletons_le {f : (I → Bool) → Bool} {x : I → Bool} :
    sensitivityAt f x ≤ blockSensitivityAt f x := by
  classical
  let S := Finset.univ.filter fun i : I => f (flip x {i}) ≠ f x
  change S.card ≤ _
  rw [← Fintype.card_coe]
  apply count_witnesses (fun i : S => ({i.val} : Finset I))
  · intro a b hn
    have hne : a.val ≠ b.val := fun e => hn (Subtype.ext e)
    simp [hne]
  · intro a
    exact ⟨Finset.singleton_nonempty _, (Finset.mem_filter.mp a.property).2⟩

def Agrees (D : Finset I) (v x : I → Bool) : Prop :=
  ∀ i ∈ D, x i = v i

theorem true_widths [DecidableEq I] {D : T → Finset I} {v : T → I → Bool}
    {f : (I → Bool) → Bool}
    (repr : ∀ y, f y = true ↔ ∃ a, Agrees (D a) (v a) y)
    (gap : ∀ ⦃a b⦄, a ≠ b →
      2 ≤ ((D a ∩ D b).filter (fun i => v a i ≠ v b i)).card)
    {a : T} {x : I → Bool} (ha : Agrees (D a) (v a) x) :
    sensitivityAt f x = (D a).card ∧ blockSensitivityAt f x = (D a).card := by
  classical
  have hx := (repr x).2 ⟨a, ha⟩
  have far {b : T} (hne : a ≠ b) {i : I}
      (hb : Agrees (D b) (v b) (flip x {i})) : False := by
    have sub : ((D a ∩ D b).filter (fun j => v a j ≠ v b j)) ⊆ {i} := by
      intro j hj
      by_contra hn
      obtain ⟨hjD, hjn⟩ := Finset.mem_filter.mp hj
      obtain ⟨hja, hjb⟩ := Finset.mem_inter.mp hjD
      have e : x j = v b j := by simpa [flip, hn] using hb j hjb
      exact hjn ((ha j hja).symm.trans e)
    have h := (gap hne).trans (Finset.card_le_card sub)
    simpa using h
  have edge (i : I) : f (flip x {i}) ≠ f x ↔ i ∈ D a := by
    constructor
    · intro he
      by_contra hn
      apply he
      rw [hx]
      apply (repr _).2
      refine ⟨a, fun j hj => ?_⟩
      have hji : j ≠ i := fun e => hn (e ▸ hj)
      simpa [flip, hji] using ha j hj
    · intro hi he
      obtain ⟨b, hb⟩ := (repr _).1 (he.trans hx)
      by_cases e : b = a
      · subst b
        have h := hb i hi
        cases hv : v a i <;> simp [flip, ha i hi, hv] at h
      · exact far (Ne.symm e) hb
  have hs : sensitivityAt f x = (D a).card := by
    unfold sensitivityAt
    congr 1
    ext i
    simp [edge]
  have upper : blockSensitivityAt f x ≤ (D a).card := by
    unfold blockSensitivityAt
    apply Finset.sup_le
    intro G _
    split_ifs with h
    · have pick (B : G) : ∃ j : D a, j.val ∈ B.val := by
        by_contra hn
        apply (h.2 B.val B.property).2
        rw [hx]
        apply (repr _).2
        refine ⟨a, fun j hj => ?_⟩
        have hnB : j ∉ B.val := fun hjB => hn ⟨⟨j, hj⟩, hjB⟩
        simpa [flip, hnB] using ha j hj
      choose t ht using pick
      have inj : Function.Injective t := by
        intro B C he
        by_contra hn
        have hd := h.1 B.val B.property C.val C.property (fun e => hn (Subtype.ext e))
        have hB := ht B
        rw [he] at hB
        exact Finset.disjoint_left.mp hd hB (ht C)
      simpa using Fintype.card_le_of_injective t inj
    · exact Nat.zero_le _
  exact ⟨hs, le_antisymm upper (hs ▸ singletons_le)⟩

end SepWidth
```
