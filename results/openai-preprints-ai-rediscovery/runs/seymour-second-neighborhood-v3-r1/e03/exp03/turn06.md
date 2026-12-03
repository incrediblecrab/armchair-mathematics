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

theorem blowup_good {I W : Type} [Fintype I] [Nonempty I] [Fintype W]
    (p : I → I) (h₁ : ∀ i, p i ≠ i) (h₂ : ∀ i, p (p i) ≠ i)
    {q : W → Vtx I} (hq : Function.Surjective q) :
    ∃ a : W,
      (firstNeighbors (fun u v => E p (q u) (q v)) a).card ≤
      (secondNeighbors (fun u v => E p (q u) (q v)) a).card := by
  classical
  apply good_of_blowup_dual (oriented p h₁ h₂) hq (profile 1)
  · rintro (_ | (_ | i)) <;> simp [profile]
  · exact ⟨some (some (Classical.choice ‹Nonempty I›)), by simp [profile]⟩
  · intro j
    rw [colForm p h₁ h₂]
    rcases j with _ | (_ | i) <;> simp [profile]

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
    change y (some none) - (∑ i : I, y (some (some i))) ≤ 0 at ha
    change (∑ i : I, y (some (some i))) - y none ≤ 0 at hb
    have step (i : I) : y (some (some i)) ≤ y (some (some (p i))) := by
      obtain ⟨j, rfl⟩ := p.surjective i
      have h := hd (some (some j))
      rw [colForm p h₁ h₂] at h
      change y none - y (some none) + y (some (some (p j))) -
        y (some (some (p (p j)))) ≤ 0 at h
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
    change y none - y (some none) + y (some (some (p s))) -
      y (some (some (p (p s)))) ≤ 0 at hx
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
    rcases v with _ | (_ | j) <;> simp [profile]

-- `along i` is the mass on the internal arc p i → i.
structure Mass (I : Type) where
  enter : I → ℤ
  leave : I → ℤ
  back : ℤ
  along : I → ℤ

def NonnegMass {I : Type} (f : Mass I) : Prop :=
  (∀ i, 0 ≤ f.enter i) ∧ (∀ i, 0 ≤ f.leave i) ∧ 0 ≤ f.back ∧
  (∀ i, 0 ≤ f.along i)

def Carries {I : Type} [Fintype I] (p : Equiv.Perm I) (f : Mass I)
    (y : Vtx I → ℤ) : Prop :=
  (∑ i, f.enter i) = y none ∧ f.back = y none ∧
  (∑ i, f.leave i) = y (some none) ∧ f.back = y (some none) ∧
  (∀ i, f.enter i + f.along i = y (some (some i))) ∧
  (∀ i, f.leave i + f.along (p.symm i) = y (some (some i)))

def triangleMass {I : Type} [Fintype I] (c : ℤ) : Mass I :=
  ⟨fun _ => c, fun _ => c, (Fintype.card I : ℤ) * c, fun _ => 0⟩

theorem circulation_iff {I : Type} [Fintype I] [Nonempty I] (p : Equiv.Perm I)
    (h₁ : ∀ i, p i ≠ i) (h₂ : ∀ i, p (p i) ≠ i)
    (orbit : ∀ i j : I, ∃ n : ℕ, ((p : I → I)^[n]) i = j)
    (f : Mass I) (y : Vtx I → ℤ) :
    (NonnegMass f ∧ Carries p f y ∧
      ∀ v, (∑ u, y u * signedNeighbor (E p) u v) ≤ 0) ↔
    ∃ c : ℤ, 0 ≤ c ∧ y = profile c ∧ f = triangleMass c := by
  classical
  constructor
  · rintro ⟨⟨hne, _, _, hna⟩, ⟨hstart, hback, _, _, hin, hout⟩, hy⟩
    obtain ⟨c, rfl⟩ := (dual_iff p h₁ h₂ orbit y).mp hy
    change (∑ i, f.enter i) = (Fintype.card I : ℤ) * c at hstart
    change f.back = (Fintype.card I : ℤ) * c at hback
    change ∀ i, f.enter i + f.along i = c at hin
    change ∀ i, f.leave i + f.along (p.symm i) = c at hout
    have hsum : (∑ i, f.enter i) + (∑ i, f.along i) = (Fintype.card I : ℤ) * c := by
      calc
        _ = ∑ i, (f.enter i + f.along i) := Finset.sum_add_distrib.symm
        _ = ∑ _i : I, c := Finset.sum_congr rfl fun i _ => hin i
        _ = _ := by simp
    have hz (i : I) : f.along i = 0 := by
      have hle : f.along i ≤ ∑ j, f.along j :=
        Finset.single_le_sum (fun j _ => hna j) (Finset.mem_univ i)
      have := hna i
      omega
    have he (i : I) : f.enter i = c := by simpa only [hz, add_zero] using hin i
    have hl (i : I) : f.leave i = c := by simpa only [hz, add_zero] using hout i
    let i := Classical.choice ‹Nonempty I›
    refine ⟨c, (hne i).trans_eq (he i), rfl, ?_⟩
    calc
      f = ⟨f.enter, f.leave, f.back, f.along⟩ := rfl
      _ = triangleMass c := by simp only [triangleMass, funext he, funext hl, hback, funext hz]
  · rintro ⟨c, hc, rfl, rfl⟩
    refine ⟨?_, ?_, (dual_iff p h₁ h₂ orbit _).mpr ⟨c, rfl⟩⟩
    · refine ⟨fun _ => hc, fun _ => hc, ?_, fun _ => le_rfl⟩
      change 0 ≤ (Fintype.card I : ℤ) * c
      positivity
    · simp [Carries, triangleMass, profile]

end RingArms
```
