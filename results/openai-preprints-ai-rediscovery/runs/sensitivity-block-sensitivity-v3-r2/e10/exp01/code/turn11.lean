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

-- from e09/library/l00
namespace SpectralPacking

noncomputable def step {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (v : (I → Bool) → ℝ) (x : I → Bool) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => f (flip x {i}) ≠ f x), v (flip x {i})

theorem step_domination {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    {v w : (I → Bool) → ℝ} {a : ℝ} (h : ∀ y, v y ≤ a * w y) (x : I → Bool) :
    step f v x ≤ a * step f w x := by
  classical
  unfold step
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h _

theorem step_one {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    step f (fun _ => 1) x = (sensitivityAt f x : ℝ) := by
  classical
  simp [step, sensitivityAt]

end SpectralPacking

namespace SyndromePacking

abbrev Cube (d : ℕ) := Fin d → Bool
def tr {d : ℕ} (x t : Cube d) : Cube d := fun j => Bool.xor (x j) (t j)

theorem tr_comm {d : ℕ} (x y : Cube d) : tr x y = tr y x := by
  funext j
  change Bool.xor (x j) (y j) = Bool.xor (y j) (x j)
  cases x j <;> cases y j <;> rfl

theorem tr_zero {d : ℕ} (x : Cube d) : tr (fun _ => false) x = x := by
  funext j
  change Bool.xor false (x j) = x j
  cases x j <;> rfl

def rising {d : ℕ} (g : Cube d → Bool) (t : Cube d) : Finset (Cube d) :=
  Finset.univ.filter fun z => g z = false ∧ g (tr z t) = true

/-- For a singleton row its rising edge starts at zero; for a pair row the
edge for each coordinate starts at its mate. At another accepting endpoint,
every failed exit therefore consumes a distinct sensitive mate. -/
theorem misses_at_endpoint {d s : ℕ} {I : Type} (T U : Finset I)
    (v : I → Cube d) (g : Cube d → Bool) (base : I → Cube d) (mate : I → I)
    (hmT : ∀ i ∈ U, mate i ∈ T)
    (hinj : ∀ i ∈ U, ∀ j ∈ U, mate i = mate j → i = j)
    (hbase : ∀ i ∈ U, base i = (fun _ => false) ∨ base i = v (mate i))
    (e : Cube d) (he : g e = true)
    (hs : (T.filter fun k => g (tr e (v k)) ≠ g e).card ≤ s) :
    (U.filter fun i => tr (base i) e ∈ rising g (v i)).card ≤ s := by
  classical
  let M := U.filter fun i => tr (base i) e ∈ rising g (v i)
  let D := T.filter fun k => g (tr e (v k)) ≠ g e
  have hh (i : ↥M) : mate i ∈ D := by
    obtain ⟨hi, hA⟩ := Finset.mem_filter.mp i.property
    have hz := (Finset.mem_filter.mp hA).2.1
    rcases hbase i hi with h | h
    · rw [h, tr_zero, he] at hz
      contradiction
    · rw [h, tr_comm] at hz
      exact Finset.mem_filter.mpr ⟨hmT i hi, by simp [hz, he]⟩
  let F : ↥M → ↥D := fun i => ⟨mate i, hh i⟩
  have hF : Function.Injective F := by
    intro i j h
    exact Subtype.ext (hinj i (Finset.mem_filter.mp i.property).1
      j (Finset.mem_filter.mp j.property).1 (congrArg Subtype.val h))
  have hc : M.card ≤ D.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF
  exact hc.trans hs

theorem double_count_misses {I J : Type} (U : Finset I) (rows : Finset J)
    (miss : I → J → Prop) [DecidableRel miss] (s : ℕ)
    (h : ∀ j ∈ rows, (U.filter fun i => miss i j).card ≤ s) :
    (∑ i ∈ U, (rows.filter (miss i)).card) ≤ rows.card*s := by
  classical
  have hc {V : Type} (A : Finset V) (p : V → Prop) [DecidablePred p] :
      (A.filter p).card = ∑ x ∈ A, if p x then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  calc
    _ = ∑ i ∈ U, ∑ j ∈ rows, if miss i j then 1 else 0 := by
      exact Finset.sum_congr rfl fun i _ => hc rows (miss i)
    _ = ∑ j ∈ rows, ∑ i ∈ U, if miss i j then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _j ∈ rows, s := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← hc]
      exact h j hj
    _ = _ := by simp

/-- Numerical contradiction using the total rising-edge budget at rank ten.
`U` consists of singleton and pair coordinates, `M i` counts missed rows. -/
theorem rank_ten_charge {I : Type} (T U : Finset I) (hUT : U ⊆ T)
    (R M : I → ℕ) (hn : 30 ≤ T.card) (hu : 24 ≤ U.card)
    (hr : ∀ i ∈ T, 64 ≤ R i) (hR : ∑ i ∈ T, R i ≤ 2048)
    (hM : ∑ i ∈ U, M i ≤ 68)
    (hh : ∀ i ∈ U, (16 - M i)*32 ≤ 6*R i) : False := by
  classical
  have he (i) (hi : i ∈ T) : R i = 64 + (R i - 64) := by have := hr i hi; omega
  have htot : (∑ i ∈ T, R i) = T.card*64 + ∑ i ∈ T, (R i - 64) := by
    calc
      _ = ∑ i ∈ T, (64 + (R i - 64)) := Finset.sum_congr rfl he
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have hsur : (∑ i ∈ U, (R i - 64)) ≤ ∑ i ∈ T, (R i - 64) :=
    Finset.sum_le_sum_of_subset_of_nonneg hUT (by intros; omega)
  have hc (i) (hi : i ∈ U) : 128 ≤ M i * 32 + 6 * (R i - 64) := by
    have := hh i hi
    have := hr i (hUT hi)
    omega
  have hsum := Finset.sum_le_sum hc
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  omega

end SyndromePacking



end Problem
