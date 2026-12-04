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

def packet (x : Fin 39 → Bool) (p : Fin 3) : List ℕ :=
  (List.ofFn fun j : Fin 4 =>
    (x ⟨8*p.val + 2*j.val, by omega⟩).toNat +
    (x ⟨8*p.val + 2*j.val + 1, by omega⟩).toNat).mergeSort
      (fun a b => decide (a ≤ b))

-- Packets remain ordered and the last 15 bits are recorded verbatim.
def key (x : Fin 39 → Bool) : List (List ℕ) × List Bool :=
  (List.ofFn (packet x),
   List.ofFn fun j : Fin 15 => x ⟨24 + j.val, by omega⟩)

def dirs (x y : Fin 39 → Bool) : Finset (Fin 39) :=
  Finset.univ.filter fun i => key (toggle x i) = key y

theorem count_sensitive (f : (Fin 39 → Bool) → Bool) (x : Fin 39 → Bool)
    (S : Finset (Fin 39)) (h : ∀ i ∈ S, f (toggle x i) ≠ f x) :
    S.card ≤ sensitivity f := by
  classical
  have he (i : Fin 39) : flip x {i} = toggle x i := by
    funext j
    simp [flip, toggle]
  calc
    S.card ≤ sensitivityAt f x := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he i) ▸ h i hi⟩
    _ ≤ sensitivity f := Finset.le_sup (Finset.mem_univ x)

theorem forced (f : (Fin 39 → Bool) → Bool)
    (hinv : ∀ x y, key x = key y → f x = f y)
    (hs : sensitivity f < 6) {x y : Fin 39 → Bool}
    (hd : 6 ≤ (dirs x y).card) : f x = f y := by
  by_contra hn
  have hb := count_sensitive f x (dirs x y) (by
    intro i hi
    have hk : key (toggle x i) = key y := (Finset.mem_filter.mp hi).2
    rw [hinv _ _ hk]
    exact Ne.symm hn)
  omega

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem steps : ∀ (t : Fin 7) (k : Fin 6),
    mask t k.val = mask t (k.val+1) ∨
    6 ≤ (dirs (input (mask t k.val)) (input (mask t (k.val+1)))).card := by
  decide +kernel

def completions : Finset (Fin 39) := {1, 3, 9, 11, 17, 19}

set_option maxRecDepth 100000 in
theorem ends : ∀ i : Fin 39, i ∈ completions → ∃ t : Fin 6, ∀ j : Fin 39,
    toggle (input (mask 6 6)) i j = input (mask t.castSucc 6) j := by
  decide +kernel

theorem sensitivity_ge_six (f : (Fin 39 → Bool) → Bool)
    (hinv : ∀ x y, key x = key y → f x = f y)
    (hpins : ∀ t : Fin 6, f (input (pin t.castSucc)) ≠ f (input 0)) :
    6 ≤ sensitivity f := by
  by_contra! hsmall
  have hchain (t : Fin 7) (k : ℕ) (hk : k ≤ 6) :
      f (input (mask t k)) = f (input (pin t)) := by
    induction k with
    | zero => simp [mask, halves]
    | succ k ih =>
      have hk' : k < 6 := by omega
      rcases steps t ⟨k, hk'⟩ with he | hd
      · exact (congrArg (fun m => f (input m)) he).symm.trans (ih (by omega))
      · exact (forced f hinv hsmall hd).symm.trans (ih (by omega))
  have hz : f (input (mask 6 6)) = f (input 0) := hchain 6 6 le_rfl
  have hb := count_sensitive f (input (mask 6 6)) completions (by
    intro i hi
    obtain ⟨t, ht⟩ := ends i hi
    rw [funext ht, hchain t.castSucc 6 le_rfl, hz]
    exact hpins t)
  have hc : completions.card = 6 := by decide
  omega

end PairPacket39



end Problem
