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

namespace Rect

noncomputable def bits {I : Type} (S : Finset I) : I → Bool :=
  fun i => decide (i ∈ S)

def Row {I : Type} (f : (I → Bool) → Bool) (B : Finset I) : Prop :=
  B.Nonempty ∧ ∀ S ⊆ B, f (bits S) = decide (S = B)

structure Packing (I K : Type) (f : (I → Bool) → Bool) where
  block : K → Finset I
  row : ∀ k, Row f (block k)
  sep : ∀ k l, k ≠ l → Disjoint (block k) (block l)

def line (m r : ℕ) (k : Fin m) : Finset (Fin m × Fin r) :=
  {k} ×ˢ Finset.univ

def twist {I : Type} (x z : I → Bool) : I → Bool :=
  fun i => if z i then !(x i) else x i

def norm {I : Type} (f : (I → Bool) → Bool) (x z : I → Bool) : Bool :=
  decide (f (twist x z) ≠ f x)

theorem twist_bits {I : Type} (x : I → Bool) (A : Finset I) :
    twist x (bits A) = flip x A := by
  classical
  funext i
  by_cases hi : i ∈ A <;> simp [twist, bits, flip, hi]

theorem twist_flip {I : Type} (x z : I → Bool) (i : I) :
    twist x (flip z {i}) = flip (twist x z) {i} := by
  classical
  funext j
  by_cases hj : j = i
  · subst j
    cases he : z i <;> simp [twist, flip, he]
  · simp [twist, flip, hj]

theorem sensitivity_norm {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    sensitivity (norm f x) ≤ sensitivity f := by
  classical
  apply Finset.sup_le
  intro z _
  apply le_trans _ (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ (twist x z)))
  apply Finset.card_le_card
  intro i hi
  have hn := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he =>
    hn (by simp only [norm, twist_flip, he])⟩

theorem shrink {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (B : Finset I) (hb : f (flip x B) ≠ f x) :
    ∃ M ⊆ B, Row (norm f x) M := by
  classical
  let F := B.powerset.filter fun S => norm f x (bits S) = true
  have hB : B ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), by simp [norm, twist_bits, hb]⟩
  obtain ⟨M, hM, hmin⟩ := F.exists_min_image Finset.card ⟨B,hB⟩
  obtain ⟨hsub, hacc⟩ := Finset.mem_filter.mp hM
  have hm := Finset.mem_powerset.mp hsub
  refine ⟨M, hm, Finset.nonempty_iff_ne_empty.mpr ?_, ?_⟩
  · rintro rfl
    simpa [norm, twist_bits, flip] using hacc
  · intro S hs
    by_cases he : S = M
    · subst S
      simpa using hacc
    · have hlt : S.card < M.card := Finset.card_lt_card (lt_of_le_of_ne hs he)
      cases ha : norm f x (bits S) with
      | false => simp [he]
      | true =>
        have hmem : S ∈ F := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hs hm),ha⟩
        exact (Nat.not_lt_of_ge (hmin S hmem) hlt).elim

theorem P_of_packing
    (H : ∀ {I K : Type} [Fintype I] [Fintype K] [Nonempty K]
      {f : (I → Bool) → Bool}, Packing I K f → Fintype.card K ≤ sensitivity f ^ 2) : P := by
  classical
  refine ⟨1, fun n f => ?_⟩
  have h : blockSensitivity f ≤ sensitivity f ^ 2 := by
    apply Finset.sup_le
    intro x _
    apply Finset.sup_le
    intro A _
    split
    next hA =>
      by_cases hne : A.Nonempty
      · letI : Nonempty ↥A := ⟨⟨hne.choose,hne.choose_spec⟩⟩
        choose B hsub hrow using
          fun k : ↥A => shrink f x k.val (hA.2 k.val k.property).2
        let p : Packing (Fin n) (↥A) (norm f x) := {
          block := B
          row := hrow
          sep := fun k l hkl => Finset.disjoint_left.mpr fun i hi hi' =>
            Finset.disjoint_left.mp (hA.1 _ k.property _ l.property
              (fun he => hkl (Subtype.ext he))) (hsub k hi) (hsub l hi') }
        simpa only [Fintype.card_coe] using
          (H p).trans (Nat.pow_le_pow_left (sensitivity_norm f x) 2)
      · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    next => exact Nat.zero_le _
  rw [one_mul]
  exact_mod_cast h

theorem exp_compare (x y C k : ℕ)
    (h : ∀ t : ℕ, x^t ≤ C * (t+1)^k * y^t) : x ≤ y := by
  by_contra! hl
  have hy : 0 < y := by
    by_contra! hy
    have e : y = 0 := by omega
    simpa [e] using h 1
  have lower (v : ℕ) : (v+1)*y^v ≤ x^(v+1) := by
    induction v with
    | zero => simpa using (show 1 ≤ x by omega)
    | succ v ih =>
      calc
        (v+1+1)*y^(v+1) = ((v+1)*y^v)*y + y^(v+1) := by ring
        _ ≤ x^(v+1)*y + x^(v+1) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.pow_le_pow_left hl.le _)
        _ = x^(v+1)*(y+1) := by ring
        _ ≤ x^(v+1)*x := Nat.mul_le_mul_left _ hl
        _ = _ := by rw [pow_succ x (v+1)]
  have absurdBound (v : ℕ) : v+1 ≤ C*(k+2)^k*y^(k+1) := by
    let F := (v+1)^k*(y^v)^(k+1)
    have hF : 0 < F := by dsimp [F]; positivity
    have ht : (v+1)*(k+1)+1 ≤ (v+1)*(k+2) := by nlinarith
    have hh : (v+1)*F ≤ (C*(k+2)^k*y^(k+1))*F := by
      calc
        (v+1)*F = ((v+1)*y^v)^(k+1) := by
          rw [mul_pow, pow_succ (v+1) k]
          dsimp [F]
          ring
        _ ≤ (x^(v+1))^(k+1) := Nat.pow_le_pow_left (lower v) _
        _ = x^((v+1)*(k+1)) := (pow_mul _ _ _).symm
        _ ≤ _ := h ((v+1)*(k+1))
        _ ≤ C*((v+1)*(k+2))^k*y^((v+1)*(k+1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))
        _ = _ := by
          rw [mul_pow, pow_mul, pow_succ y v, mul_pow]
          dsimp [F]
          ring
    exact Nat.le_of_mul_le_mul_right hh hF
  have hh := absurdBound (C*(k+2)^k*y^(k+1))
  omega

def Amplification : Prop :=
  ∀ {I K : Type} [Fintype I] [Fintype K] [Nonempty K]
    {f : (I → Bool) → Bool} (p : Packing I K f) (t : ℕ),
    ∃ (m r : ℕ) (g : (Fin m × Fin r → Bool) → Bool),
      Fintype.card K ^ t ≤ (t+1)^(Fintype.card K)*m ∧
      sensitivity g ≤ sensitivity f ^ t ∧ r ≤ sensitivity g ∧
      ∀ k, Row g (line m r k)

def RectangularBound : Prop :=
  ∃ C a : ℕ, ∀ (m r b : ℕ) (g : (Fin m × Fin r → Bool) → Bool),
    r ≤ 2^b → (∀ k, Row g (line m r k)) →
    m ≤ C*(b+1)^a*(sensitivity g)^2

theorem P_of_rectangular (amp : Amplification) (rect : RectangularBound) : P := by
  classical
  obtain ⟨C,a,H⟩ := rect
  apply P_of_packing
  intro I K iI iK ne f p
  let s := sensitivity f
  let N := Fintype.card K
  change N ≤ s^2
  apply exp_compare N (s^2) (C*(s+1)^a) (N+a)
  intro t
  obtain ⟨m,r,g,hN,hs,hr,hrow⟩ := amp p t
  have h2 : r ≤ 2^(s*t) := calc
    r ≤ s^t := hr.trans hs
    _ ≤ (2^s)^t := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
    _ = _ := (pow_mul _ _ _).symm
  have hst : s*t+1 ≤ (s+1)*(t+1) := by nlinarith
  have hh : m ≤ C*((s+1)*(t+1))^a*(s^t)^2 :=
    (H m r (s*t) g h2 hrow).trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hst _)) (Nat.pow_le_pow_left hs _))
  calc
    N^t ≤ (t+1)^N*m := hN
    _ ≤ (t+1)^N*(C*((s+1)*(t+1))^a*(s^t)^2) := Nat.mul_le_mul_left _ hh
    _ = _ := by
      rw [mul_pow, pow_add, ← pow_mul, ← pow_mul, Nat.mul_comm t 2]
      ring

end Rect



end Problem
