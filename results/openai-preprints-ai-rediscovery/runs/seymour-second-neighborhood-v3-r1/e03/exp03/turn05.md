```lean
namespace RingArms
open _root_.Problem.Problem

abbrev Vtx (I : Type) := Option (Option I)

def E {I : Type} (p : I → I) : Vtx I → Vtx I → Prop
  | none, some (some _) => True
  | some (some _), some none => True
  | some none, none => True
  | some (some i), some (some j) => i = p j
  | _, _ => False

def S {I : Type} (p : I → I) : Vtx I → Vtx I → Prop
  | none, some none => True
  | some none, some (some _) => True
  | some (some _), none => True
  | some (some i), some (some j) => i = p (p j)
  | _, _ => False

private theorem existsV {I : Type} (q : Vtx I → Prop) :
    (∃ u, q u) ↔ q none ∨ q (some none) ∨ ∃ i, q (some (some i)) := by
  constructor
  · rintro ⟨(_ | (_ | i)), h⟩ <;> aesop
  · rintro (h | h | ⟨i,h⟩) <;> exact ⟨_,h⟩

theorem oriented {I : Type} (p : I → I)
    (h₁ : ∀ i, p i ≠ i) (h₂ : ∀ i, p (p i) ≠ i) : IsOriented (E p) := by
  constructor
  · rintro (_ | (_ | i)) <;> simp [E] <;> grind
  · rintro (_ | (_ | i)) (_ | (_ | j)) <;> simp [E] <;> grind

theorem memS {I : Type} [Fintype I] [Nonempty I] (p : I → I)
    (h₁ : ∀ i, p i ≠ i) (h₂ : ∀ i, p (p i) ≠ i) (u v : Vtx I) :
    v ∈ secondNeighbors (E p) u ↔ S p u v := by
  classical
  rcases u with _ | (_ | i) <;> rcases v with _ | (_ | j) <;>
    simp [secondNeighbors, existsV, E, S] <;> grind

theorem colForm {I : Type} [Fintype I] [Nonempty I] (p : I → I)
    (h₁ : ∀ i, p i ≠ i) (h₂ : ∀ i, p (p i) ≠ i) (y : Vtx I → ℤ)
    (v : Vtx I) :
    (∑ u, y u * signedNeighbor (E p) u v) =
    match v with
    | none => y (some none) - ∑ i : I, y (some (some i))
    | some none => (∑ i : I, y (some (some i))) - y none
    | some (some j) => y none - y (some none) +
        y (some (some (p j))) - y (some (some (p (p j)))) := by
  classical
  rcases v with _ | (_ | j) <;>
    simp [Fintype.sum_option, signedNeighbor, firstNeighbors, memS p h₁ h₂,
      E, S, mul_sub, Finset.sum_sub_distrib, mul_ite] <;> ring

def profile {I : Type} [Fintype I] (c : ℤ) : Vtx I → ℤ
  | none => (Fintype.card I : ℤ) * c
  | some none => (Fintype.card I : ℤ) * c
  | some (some _) => c

theorem dual_iff {I : Type} [Fintype I] [Nonempty I] (p : Equiv.Perm I)
    (h₁ : ∀ i, p i ≠ i) (h₂ : ∀ i, p (p i) ≠ i)
    (orbit : ∀ i j : I, ∃ n : ℕ, ((p : I → I)^[n]) i = j)
    (y : Vtx I → ℤ) :
    (∀ v, (∑ u, y u * signedNeighbor (E p) u v) ≤ 0) ↔
      ∃ c : ℤ, y = profile c := by
  classical
  constructor
  · intro hd
    have ha := hd none
    have hb := hd (some none)
    rw [colForm p h₁ h₂] at ha hb
    have step (i : I) : y (some (some i)) ≤ y (some (some (p i))) := by
      obtain ⟨j, rfl⟩ := p.surjective i
      have h := hd (some (some j))
      rw [colForm p h₁ h₂] at h
      omega
    have walk (i : I) (n : ℕ) :
        y (some (some i)) ≤ y (some (some (((p : I → I)^[n]) i))) := by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (step _)
    have between (i j : I) : y (some (some i)) ≤ y (some (some j)) := by
      obtain ⟨n, hn⟩ := orbit i j
      simpa only [hn] using walk i n
    let s : I := Classical.choice ‹Nonempty I›
    let c := y (some (some s))
    have hc (i : I) : y (some (some i)) = c :=
      le_antisymm (between i s) (between s i)
    have hs : (∑ i : I, y (some (some i))) = (Fintype.card I : ℤ) * c := by
      simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hx := hd (some (some s))
    rw [colForm p h₁ h₂] at hx
    simp only [hc] at hx
    refine ⟨c, funext ?_⟩
    rintro (_ | (_ | i))
    · change y none = (Fintype.card I : ℤ) * c
      omega
    · change y (some none) = (Fintype.card I : ℤ) * c
      omega
    · exact hc i
  · rintro ⟨c, rfl⟩ v
    rw [colForm p h₁ h₂]
    rcases v with _ | (_ | j) <;> simp [profile, nsmul_eq_mul]

end RingArms
```
