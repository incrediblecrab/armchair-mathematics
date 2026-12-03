```lean
namespace Sep

variable {T I : Type} [DecidableEq I]

def Fits (P N : Finset I) (x : I → Bool) : Prop :=
  (∀ i ∈ P, x i = true) ∧ (∀ i ∈ N, x i = false)

noncomputable def dnf (pos neg : T → Finset I) (x : I → Bool) : Bool := by
  classical
  exact decide (∃ a, Fits (pos a) (neg a) x)

theorem dnf_true {pos neg : T → Finset I} {x : I → Bool} :
    dnf pos neg x = true ↔ ∃ a, Fits (pos a) (neg a) x := by
  classical
  simp [dnf]

theorem fits_glue {P N A B : Finset I} {x : I → Bool}
    (hd : Disjoint A B) (ha : Fits P N (flip x A)) (hb : Fits P N (flip x B)) :
    Fits P N x := by
  have glue (i : I) (v : Bool) (u : flip x A i = v) (w : flip x B i = v) :
      x i = v := by
    by_cases h : i ∈ A
    · have h' : i ∉ B := Finset.disjoint_left.mp hd h
      simpa [flip, h'] using w
    · simpa [flip, h] using u
  exact ⟨fun i hi => glue i true (ha.1 i hi) (hb.1 i hi),
         fun i hi => glue i false (ha.2 i hi) (hb.2 i hi)⟩

def clash (pos neg : T → Finset I) (a b : T) : Finset I :=
  (neg a ∩ pos b) ∪ (neg b ∩ pos a)

theorem clash_subset {pos neg : T → Finset I} {a b : T} {A B : Finset I}
    {x : I → Bool} (ha : Fits (pos a) (neg a) (flip x A))
    (hb : Fits (pos b) (neg b) (flip x B)) :
    clash pos neg a b ⊆ A ∪ B := by
  intro i hi
  by_contra hn
  have hA : i ∉ A := fun h => hn (Finset.mem_union_left _ h)
  have hB : i ∉ B := fun h => hn (Finset.mem_union_right _ h)
  rcases Finset.mem_union.mp hi with h | h
  · have u := ha.2 i (Finset.mem_inter.mp h).1
    have v := hb.1 i (Finset.mem_inter.mp h).2
    simp [flip, hA, hB] at u v
    simp [u] at v
  · have u := hb.2 i (Finset.mem_inter.mp h).1
    have v := ha.1 i (Finset.mem_inter.mp h).2
    simp [flip, hA, hB] at u v
    simp [u] at v

theorem false_sensitivity_le_one [Fintype I] {pos neg : T → Finset I}
    (hsep : ∀ ⦃a b⦄, a ≠ b → 3 ≤ (clash pos neg a b).card)
    {x : I → Bool} (hx : dnf pos neg x = false) :
    sensitivityAt (dnf pos neg) x ≤ 1 := by
  classical
  unfold sensitivityAt
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hij
  have hit {r : I} (hr : dnf pos neg (flip x {r}) ≠ dnf pos neg x) :
      ∃ a, Fits (pos a) (neg a) (flip x {r}) := by
    apply dnf_true.mp
    simpa [hx] using hr
  obtain ⟨a, ha⟩ := hit (Finset.mem_filter.mp hi).2
  obtain ⟨b, hb⟩ := hit (Finset.mem_filter.mp hj).2
  by_cases hab : a = b
  · subst b
    have hd : Disjoint ({i} : Finset I) {j} := by simp [hij]
    have h := dnf_true.mpr ⟨a, fits_glue hd ha hb⟩
    simp [hx] at h
  · have h := (hsep hab).trans (Finset.card_le_card (clash_subset ha hb))
    have h' := h.trans (Finset.card_union_le ({i} : Finset I) {j})
    simp at h'

theorem false_blockSensitivity_le_terms [Fintype T] [Fintype I]
    {pos neg : T → Finset I} {x : I → Bool} (hx : dnf pos neg x = false) :
    blockSensitivityAt (dnf pos neg) x ≤ Fintype.card T := by
  classical
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro G _
  split_ifs with h
  · have hit (B : G) : ∃ a, Fits (pos a) (neg a) (flip x B.val) := by
      apply dnf_true.mp
      simpa [hx] using (h.2 B.val B.property).2
    choose t ht using hit
    have hinj : Function.Injective t := by
      intro A B he
      by_contra hn
      have hne : A.val ≠ B.val := fun e => hn (Subtype.ext e)
      have hd := h.1 A.val A.property B.val B.property hne
      have hB := ht B
      rw [← he] at hB
      have htrue := dnf_true.mpr ⟨t A, fits_glue hd (ht A) hB⟩
      simp [hx] at htrue
    simpa using Fintype.card_le_of_injective t hinj
  · exact Nat.zero_le _

end Sep
```
