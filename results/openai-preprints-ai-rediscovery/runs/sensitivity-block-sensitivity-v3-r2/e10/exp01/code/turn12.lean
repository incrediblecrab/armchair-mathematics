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

def exits {d : ℕ} (A : Finset (Cube d)) (w : Cube d) : Finset (Cube d) :=
  A.filter fun z => tr z w ∉ A

def walk {d : ℕ} {I : Type} (v : I → Cube d) : Cube d → List I → Cube d
  | z, [] => z
  | z, i :: tail => walk v (tr z (v i)) tail

theorem escaping_label {d : ℕ} {I : Type} (A : Finset (Cube d)) (v : I → Cube d)
    (z : Cube d) (r : List I) (hz : z ∈ A) (hout : walk v z r ∉ A) :
    ∃ i ∈ r, (exits A (v i)).Nonempty := by
  induction r generalizing z with
  | nil => exact False.elim (hout hz)
  | cons i tail ih =>
    by_cases h : tr z (v i) ∈ A
    · obtain ⟨k, hk, he⟩ := ih (tr z (v i)) h hout
      exact ⟨k, List.mem_cons_of_mem _ hk, he⟩
    · exact ⟨i, List.mem_cons_self, z, Finset.mem_filter.mpr ⟨hz, h⟩⟩

theorem exit_row_charge {d : ℕ} {I J : Type} [DecidableEq I]
    (T : Finset I) (v : I → Cube d) (j : I) (A : Finset (Cube d))
    (rows : Finset J) (r : J → List I)
    (hin : ∀ k ∈ rows, ∀ i ∈ r k, i ∈ T)
    (hd : ∀ k ∈ rows, ∀ l ∈ rows, ∀ i ∈ r k, i ∈ r l → k = l)
    (z : Cube d) (hz : z ∈ A) (b s : ℕ)
    (hgap : ∀ i ∈ T.erase j, (exits A (v i)).Nonempty → b ≤ (exits A (v i)).card)
    (hbudget : (∑ i ∈ T.erase j, (exits A (v i)).card) ≤ A.card * s) :
    (rows.card - 1 - (rows.filter fun k => walk v z (r k) ∈ A).card)*b ≤ A.card*s := by
  classical
  let G := rows.filter fun k => walk v z (r k) ∉ A
  let M := rows.filter fun k => walk v z (r k) ∈ A
  let E := fun i => exits A (v i)
  let B := T.filter fun i => (E i).Nonempty
  have hdis : Disjoint G M := by
    exact Finset.disjoint_left.mpr fun k hk hm =>
      (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hm).2
  have hun : G ∪ M = rows := by
    ext k
    by_cases h : walk v z (r k) ∈ A <;> simp [G, M, h]
  have hcards : G.card + M.card = rows.card := by
    rw [← Finset.card_union_of_disjoint hdis, hun]
  have hh (k : ↥G) := escaping_label A v z (r k.val) hz (Finset.mem_filter.mp k.property).2
  choose c hc he using hh
  let F : ↥G → ↥B := fun k =>
    ⟨c k, Finset.mem_filter.mpr ⟨hin k.val (Finset.mem_filter.mp k.property).1 _ (hc k), he k⟩⟩
  have hF : Function.Injective F := by
    intro k l h
    have e : c k = c l := congrArg Subtype.val h
    exact Subtype.ext (hd _ (Finset.mem_filter.mp k.property).1
      _ (Finset.mem_filter.mp l.property).1 _ (hc k) (e ▸ hc l))
  have hp : G.card ≤ B.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF
  have hsize : rows.card - 1 - M.card ≤ (B.erase j).card := by
    by_cases hj : j ∈ B
    · rw [Finset.card_erase_of_mem hj]
      omega
    · rw [Finset.erase_eq_of_notMem hj]
      omega
  calc
    _ ≤ (B.erase j).card*b := Nat.mul_le_mul_right _ hsize
    _ = ∑ _i ∈ B.erase j, b := by simp
    _ ≤ ∑ i ∈ B.erase j, (E i).card := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hi
      obtain ⟨hit, hiE⟩ := Finset.mem_filter.mp hb
      exact hgap i (Finset.mem_erase.mpr ⟨hne, hit⟩) hiE
    _ ≤ ∑ i ∈ T.erase j, (E i).card := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hi
        exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hb).1⟩
      · intros
        omega
    _ ≤ _ := hbudget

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
  have hs : U.card * 128 ≤ (∑ i ∈ U, M i) * 32 + 6 * ∑ i ∈ U, (R i - 64) := by
    calc
      _ = ∑ _i ∈ U, 128 := by simp
      _ ≤ ∑ i ∈ U, (M i*32 + 6*(R i-64)) := Finset.sum_le_sum hc
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  omega

theorem enough_short_coordinates {J : Type} (rows : Finset J) (w : J → ℕ)
    (hn : rows.card = 17) (hpos : ∀ j ∈ rows, 0 < w j)
    (hs : (rows.filter fun j => w j = 1).card ≤ 4)
    (ht : (∑ j ∈ rows, w j) ≤ 32) :
    30 ≤ ∑ j ∈ rows, w j ∧ 26 ≤ ∑ j ∈ rows, if w j ≤ 2 then w j else 0 := by
  classical
  have hf : (∑ j ∈ rows, if w j = 1 then 1 else 0) ≤ 4 := by
    rw [← Finset.sum_filter]
    simpa using hs
  have h₁ (j) (hj : j ∈ rows) : 2 ≤ w j + (if w j = 1 then 1 else 0) := by
    have := hpos j hj
    split <;> omega
  have h₂ (j) (hj : j ∈ rows) :
      6 ≤ 2*w j + (if w j ≤ 2 then w j else 0) + 3*(if w j = 1 then 1 else 0) := by
    have := hpos j hj
    split <;> split <;> omega
  have ha := Finset.sum_le_sum h₁
  have hb := Finset.sum_le_sum h₂
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hn] at ha hb
  norm_num at ha hb
  omega

end SyndromePacking



end Problem
