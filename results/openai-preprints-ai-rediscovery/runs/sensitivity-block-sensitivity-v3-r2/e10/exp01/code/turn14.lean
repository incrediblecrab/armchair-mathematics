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

def cap (D n : ℕ) : ℕ := (n - 1) + ∑ j ∈ Finset.range D, (n - 2^j)

theorem cap_step (D n : ℕ) : cap (D+1) n = cap D n + (n - 2^D) := by
  simp [cap, Finset.sum_range_succ, Nat.add_assoc]

theorem cap_exact (D n : ℕ) (hn : 2^D ≤ n) :
    cap D n + 2^D = (D+1)*n := by
  induction D with
  | zero =>
    simp only [cap, Finset.range_zero, Finset.sum_empty, Nat.add_zero, pow_zero,
      Nat.zero_add, one_mul] at *
    omega
  | succ D ih =>
    rw [pow_succ] at hn
    have h := ih (by omega)
    rw [cap_step, pow_succ, Nat.succ_mul (D+1) n]
    omega

theorem cap_shell (D n : ℕ) (hn : 2^D ≤ n) :
    cap (D+1) n + 2^(D+1) = (D+2)*n := by
  have h := cap_exact D n hn
  rw [cap_step, pow_succ, Nat.succ_mul (D+1) n]
  omega

theorem cap_strict (D n : ℕ) (hp : 0 < n) (hn : n < 2^D) :
    cap D n < D*n := by
  induction D with
  | zero => simp only [pow_zero] at hn; omega
  | succ D ih =>
    rw [pow_succ] at hn
    rw [Nat.succ_mul]
    by_cases h : n < 2^D
    · have hh := ih h
      rw [cap_step]
      omega
    · have hh := cap_shell D n (by omega)
      rw [pow_succ, Nat.succ_mul (D+1) n, Nat.succ_mul D n] at hh
      omega

theorem local_dyadic (k n : ℕ) (hp : 0 < n)
    (h : ∀ D, n ≤ 2^D → (2*k)*n ≤ 2*cap D n) : 2^k ≤ n := by
  by_contra! hn
  have hc := cap_strict k n hp hn
  have hh := h k hn.le
  rw [Nat.mul_assoc] at hh
  omega

theorem local_dyadic_extra (k n : ℕ) (hp : 0 < n)
    (h : ∀ D, n ≤ 2^D → (2*k+1)*n ≤ 2*cap D n) : 4*2^k ≤ 3*n := by
  have hn := local_dyadic k n hp (fun D hD =>
    (Nat.mul_le_mul_right n (Nat.le_succ (2*k))).trans (h D hD))
  by_cases hu : n ≤ 2^(k+1)
  · have hc := cap_shell k n hn
    have hh := h (k+1) hu
    rw [Nat.add_mul, one_mul, Nat.mul_assoc] at hh
    rw [pow_succ, Nat.add_mul] at hc
    omega
  · rw [pow_succ] at hu
    omega

/-- At rank `k+4`, take `K` to consist of `2*(k+4)-1` coordinates
partitioned into two independent sets. A rising cell for `i` has exit
budget seven on `K` if `i ∈ K`, but only six otherwise. The internal
edge cap for the two sets then gives the hypothesis `hcap`. -/
theorem near_double_basis_charge {I : Type} [DecidableEq I] (k : ℕ)
    (T K : Finset I) (hKT : K ⊆ T) (hK : K.card = 2*k+7)
    (R : I → ℕ) (hpos : ∀ i ∈ T, 0 < R i)
    (hbudget : (∑ i ∈ T, R i) ≤ 32*2^k)
    (hcap : ∀ i ∈ T, ∀ D, R i ≤ 2^D →
      K.card * R i ≤ (if i ∈ K then 7 else 6) * R i + 2*cap D (R i)) :
    4*T.card ≤ 96 + K.card := by
  classical
  have hh (i) (hi : i ∈ T) :
      4*2^k ≤ 3*R i + (if i ∈ K then 2^k else 0) := by
    by_cases hm : i ∈ K
    · have h := local_dyadic k (R i) (hpos i hi) (by
        intro D hD
        have h := hcap i hi D hD
        rw [hK, if_pos hm, Nat.add_mul] at h
        omega)
      rw [if_pos hm]
      omega
    · rw [if_neg hm, Nat.add_zero]
      apply local_dyadic_extra k (R i) (hpos i hi)
      intro D hD
      have h := hcap i hi D hD
      rw [hK, if_neg hm, Nat.add_mul] at h
      rw [Nat.add_mul, one_mul]
      omega
  have hfilter : T.filter (fun i => i ∈ K) = K := by
    ext i
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨hKT h, h⟩⟩
  have hcount : (∑ i ∈ T, if i ∈ K then 2^k else 0) = K.card * 2^k := by
    rw [← Finset.sum_filter, hfilter]
    simp
  have hf : (4*T.card)*2^k ≤ (96+K.card)*2^k := by
    calc
      _ = ∑ _i ∈ T, 4*2^k := by simp; ring
      _ ≤ ∑ i ∈ T, (3*R i + (if i ∈ K then 2^k else 0)) := Finset.sum_le_sum hh
      _ = 3*(∑ i ∈ T, R i) + K.card*2^k := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcount]
      _ ≤ 3*(32*2^k) + K.card*2^k :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 3 hbudget) _
      _ = _ := by ring
  by_contra! h
  exact (Nat.mul_lt_mul_of_pos_right h (show 0 < 2^k by positivity)).not_ge hf

end SyndromePacking



end Problem
