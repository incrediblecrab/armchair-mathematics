import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


-- from e01/library/l00
theorem independent_certificates_le_sensitivityAt
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (J : Finset (Finset I)) (cert : Finset I → Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, ∀ y : I → Bool,
      (∀ i ∈ cert B, y i = flip x B i) → f y ≠ f x)
    (hind : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint (cert A) B) :
    ∃ y : I → Bool, f y = f x ∧ J.card ≤ sensitivityAt f y := by
  classical
  let U := J.biUnion id
  let Z := U.powerset.filter fun S => f (flip x S) = f x
  have hflip0 : flip x ∅ = x := by
    funext i
    simp [flip]
  have hZ : (∅ : Finset I) ∈ Z :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [hflip0]⟩
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨∅, hZ⟩
  have hs : S ⊆ U ∧ f (flip x S) = f x := by simpa [Z] using hSZ
  have hmiss (B : {B // B ∈ J}) : ∃ i, i ∈ B.val ∧ i ∉ S := by
    by_contra! h
    apply hc B.val B.property (flip x S) ?_ hs.2
    intro i hi
    by_cases hib : i ∈ B.val
    · simp [flip, hib, h i hib]
    · have his : i ∉ S := by
        intro his
        have hiU : i ∈ J.biUnion id := hs.1 his
        obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hiU
        have hne : B.val ≠ A := by
          intro he
          exact hib (he.symm ▸ hiA)
        exact Finset.disjoint_left.mp (hind B.val B.property A hA hne) hi hiA
      simp [flip, hib, his]
  choose g hg hn using hmiss
  have hsing (i : I) (hiU : i ∈ U) (his : i ∉ S) :
      f (flip (flip x S) {i}) ≠ f (flip x S) := by
    have hiZ : insert i S ∉ Z := by
      intro hm
      have hle := hmax (insert i S) hm
      simp [his] at hle
    have hne : f (flip x (insert i S)) ≠ f x := by
      intro he
      exact hiZ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hs.1), he⟩)
    have hflip : flip (flip x S) {i} = flip x (insert i S) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip, his]
      · simp [flip, hk]
    rwa [hflip, hs.2]
  let D : Finset I :=
    Finset.univ.filter fun i => f (flip (flip x S) {i}) ≠ f (flip x S)
  let F : ↥J → ↥D :=
    fun B => ⟨g B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsing _ (Finset.mem_biUnion.mpr ⟨B.val, B.property, hg B⟩) (hn B)⟩⟩
  have hF : Function.Injective F := by
    intro A B hab
    have he : g A = g B := congrArg Subtype.val hab
    by_contra hAB
    have hne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
    exact Finset.disjoint_left.mp (hd A.val A.property B.val B.property hne)
      (hg A) (he.symm ▸ hg B)
  refine ⟨flip x S, hs.2, ?_⟩
  change J.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

-- from e08/library/l00
namespace MixedCharge

theorem mixed_dimension (h m D G : ℤ)
    (hh : 0 ≤ h) (hh2 : h ≤ 2)
    (hp : 2*m ≤ D+6*h) (hg : h*m ≤ G+3*h)
    (hc : m*(2*D+G) ≤ 3*m^2 + 8*D + 3*G) : m+2*h ≤ 18 := by
  by_contra! hbig
  have hm : 15 ≤ m := by omega
  have h₁ := mul_nonneg (show 0 ≤ 2*m-8 by omega) (show 0 ≤ D+6*h-2*m by omega)
  have h₂ := mul_nonneg (show 0 ≤ m-3 by omega) (show 0 ≤ G+3*h-h*m by omega)
  interval_cases h
  · nlinarith only [hc, h₁, h₂, mul_pos (show 0 < m by omega) (show 0 < m-16 by omega)]
  · nlinarith only [hc, h₁, h₂, mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m-17 by omega)]
  · nlinarith only [hc, h₁, h₂, sq_nonneg (m-15), hm]

end MixedCharge

namespace PairPacket39

def input (m : ℕ) (i : Fin 39) : Bool := m.testBit i.val

def toggle (x : Fin 39 → Bool) (i j : Fin 39) : Bool :=
  if j = i then !(x j) else x j

-- A packet code is (# half pairs) + 5 * (# full pairs).
def pairCode (x : Fin 39 → Bool) (p : Fin 3) (j : Fin 4) : ℕ :=
  match x ⟨8*p.val + 2*j.val, by omega⟩,
        x ⟨8*p.val + 2*j.val + 1, by omega⟩ with
  | true, true => 5
  | false, false => 0
  | _, _ => 1

def packet (x : Fin 39 → Bool) (p : Fin 3) : ℕ :=
  pairCode x p 0 + pairCode x p 1 + pairCode x p 2 + pairCode x p 3

abbrev Same (x y : Fin 39 → Bool) : Prop :=
  (∀ p : Fin 3, packet x p = packet y p) ∧
  (∀ j : Fin 15, x ⟨24+j.val, by omega⟩ = y ⟨24+j.val, by omega⟩)

theorem at_le {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    sensitivityAt f x ≤ sensitivity f := by
  unfold sensitivity
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

theorem six (f : (Fin 39 → Bool) → Bool) (x : Fin 39 → Bool)
    (g : Fin 6 → Fin 39) (hg : Function.Injective g)
    (h : ∀ j, f (toggle x (g j)) ≠ f x) : 6 ≤ sensitivity f := by
  classical
  let D := Finset.univ.filter fun i : Fin 39 => f (flip x {i}) ≠ f x
  have he (j : Fin 6) : flip x {g j} = toggle x (g j) := by
    funext l
    simp [flip, toggle]
  let F : Fin 6 → ↥D := fun j => ⟨g j, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [he j]; exact h j⟩⟩
  have hF : Function.Injective F := by
    intro a b hab
    exact hg (congrArg Subtype.val hab)
  apply le_trans _ (at_le f x)
  simpa only [sensitivityAt, D, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective F hF

def pin : Fin 7 → ℕ := ![0x03, 0x0c, 0x0300, 0x0c00, 0x030000, 0x0c0000, 0]

def halves : ℕ → ℕ
  | 0 => 0
  | 1 => 0x01
  | 2 => 0x05
  | 3 => 0x0105
  | 4 => 0x0505
  | 5 => 0x010505
  | _ => 0x050505

def mask (t : Fin 7) (k : ℕ) := pin t ||| halves k

-- Two bits of the target pair, then four bits of the last two pairs.
def dir (k j : Fin 6) : Fin 39 :=
  ⟨8 * (k.val / 2) + (if j.val < 2 then 2*(k.val % 2) + j.val else 2+j.val),
    by split <;> omega⟩

theorem dirs_inj : ∀ k a b : Fin 6, dir k a = dir k b → a = b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem steps : ∀ (t : Fin 7) (k : Fin 6),
    mask t k.val = mask t (k.val+1) ∨
    ∀ j : Fin 6, Same (toggle (input (mask t k.val)) (dir k j))
      (input (mask t (k.val+1))) := by
  decide +kernel

def lastDir : Fin 6 → Fin 39 := ![1, 3, 9, 11, 17, 19]

theorem last_inj : ∀ a b : Fin 6, lastDir a = lastDir b → a = b := by decide +kernel

set_option maxRecDepth 100000 in
theorem ends : ∀ (t : Fin 6) (j : Fin 39),
    toggle (input (mask 6 6)) (lastDir t) j = input (mask t.castSucc 6) j := by
  decide +kernel

theorem sensitivity_ge_six (f : (Fin 39 → Bool) → Bool)
    (hinv : ∀ x y, Same x y → f x = f y)
    (hpins : ∀ t : Fin 6, f (input (pin t.castSucc)) ≠ f (input 0)) :
    6 ≤ sensitivity f := by
  by_contra! hsmall
  have hchain (t : Fin 7) (k : ℕ) (hk : k ≤ 6) :
      f (input (mask t k)) = f (input (pin t)) := by
    induction k with
    | zero => simp [mask, halves]
    | succ k ih =>
      have hk' : k < 6 := by omega
      let l : Fin 6 := ⟨k, hk'⟩
      rcases steps t l with he | hd
      · exact (congrArg (fun m => f (input m)) he).symm.trans (ih (by omega))
      · have he : f (input (mask t l.val)) = f (input (mask t (l.val+1))) := by
          by_contra hn
          have hb := six f (input (mask t l.val)) (dir l) (dirs_inj l) (by
            intro j
            rw [hinv _ _ (hd j)]
            exact Ne.symm hn)
          omega
        exact he.symm.trans (ih (by omega))
  have hz : f (input (mask 6 6)) = f (input 0) := hchain 6 6 le_rfl
  have hb := six f (input (mask 6 6)) lastDir last_inj (by
    intro t
    rw [funext (ends t), hchain t.castSucc 6 le_rfl, hz]
    exact hpins t)
  omega

end PairPacket39



end Problem
