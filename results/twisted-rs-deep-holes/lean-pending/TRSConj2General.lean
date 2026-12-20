/-
Pending (December 19, 2026): Conjecture 2 of Fang, Xu and Zhu (arXiv:2403.11436) on deep holes of twisted Reed-Solomon codes, restated as open in arXiv:2612.28788, fails for k = 2 in every finite field with q >= 6. Compiled on lean-sandbox.yml (general run 50565140049, q = 7 run 50562262939, standard axioms; planted defects fail). NOT YET a result: statement review and novelty pass under way. By Claude Opus 5.5.
-/
import Mathlib

/-!
# A counterexample to Fang–Xu–Zhu, Conjecture 2 (arXiv:2403.11436, Section 5)

Quoted from the rendered arXiv page (v2): "Conjecture 2. For $2\leq k\leq q-4$, all deep holes of
${\rm TRS}_{k}(\mathbb{F}_{q},\theta)$ have generating polynomials $f(x)=ax^{k}+f_{k,\theta}(x)$ with $a\neq 0$
and $f_{k,\theta}(x)\in\mathcal{S}_{k,\theta}$."  Here (their Eq. (1) and Definition 3)
$\mathcal{S}_{k,\theta}=\{\sum_{i=0}^{k-2}f_ix^i+f_{k-1}(x^{k-1}+\theta x^k)\}$ and
${\rm TRS}_k(\mathcal A,\theta)=\{(f(\alpha_1),\dots,f(\alpha_n)) : f\in\mathcal S_{k,\theta}\}$; full length means
$\mathcal A=\mathbb F_q$.  A deep hole is a vector attaining the covering radius (maximum distance to the code).
The generating polynomial of $u$ is the unique $f$ with $\deg f\le n-1$ and $f(\alpha_i)=u_i$; since
$ax^k+f_{k,\theta}$ has degree $\le k\le q-1$, "u has generating polynomial $ax^k+f_{k,\theta}$" is equivalent to
"$u$ is the evaluation vector of $ax^k+f_{k,\theta}$", which is how it is stated below.

We state the conjecture for every finite field and refute its case $k=2$ in every finite field with $q\ge 6$ elements
(the whole range $2\le k\le q-4$ at $k=2$) and every $\theta\ne0$: swapping the values of the standard deep hole $x^2$ at the two
points $0$ and $-\theta^{-1}$ (where $x+\theta x^2$ takes the same value) gives a deep hole that is not standard.
-/

open Polynomial

namespace TRSConj2

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- An element of $\mathcal S_{k,\theta}$ with coefficient sequence `f` (only `f 0, …, f (k-1)` matter). -/
noncomputable def S (k : ℕ) (θ : F) (f : ℕ → F) : F[X] :=
  (∑ i ∈ Finset.range (k - 1), C (f i) * X ^ i) + C (f (k - 1)) * (X ^ (k - 1) + C θ * X ^ k)

/-- The full-length twisted Reed–Solomon code ${\rm TRS}_k(\mathbb F_q,\theta)$, words indexed by the field. -/
def code (k : ℕ) (θ : F) : Set (F → F) := {c | ∃ f : ℕ → F, c = fun α => (S k θ f).eval α}

/-- Distance from `u` to the code (minimum Hamming distance to a codeword). -/
noncomputable def errDist (k : ℕ) (θ : F) (u : F → F) : ℕ :=
  sInf ((fun c => hammingDist u c) '' code k θ)

/-- `u` is a deep hole: its distance to the code is the maximum over all words (the covering radius). -/
def IsDeepHole (k : ℕ) (θ : F) (u : F → F) : Prop := ∀ v : F → F, errDist k θ v ≤ errDist k θ u

/-- `u` is standard: it is the evaluation vector of $ax^k+f_{k,\theta}$ with $a\ne0$, $f_{k,\theta}\in\mathcal S_{k,\theta}$. -/
def IsStandard (k : ℕ) (θ : F) (u : F → F) : Prop :=
  ∃ a : F, a ≠ 0 ∧ ∃ f : ℕ → F, ∀ α : F, u α = (C a * X ^ k + S k θ f).eval α

end TRSConj2

open TRSConj2

/-- Fang–Xu–Zhu Conjecture 2, for every finite field `F` with `q = Fintype.card F`, every `θ ≠ 0` and `2 ≤ k ≤ q - 4`. -/
def Conjecture2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (θ : F),
    θ ≠ 0 → 2 ≤ k → k + 4 ≤ Fintype.card F → ∀ u : F → F, IsDeepHole k θ u → IsStandard k θ u

namespace TRSConj2.General

open Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The twisted monomial for k = 2: x^{k-1} + θ x^k = x + θ x^2. -/
def g (θ : F) (α : F) : F := α + θ * α ^ 2

lemma eval_S2 (θ : F) (f : ℕ → F) (α : F) : (S 2 θ f).eval α = f 0 + f 1 * g θ α := by
  simp [S, g] <;> ring

lemma mem_code2 {θ : F} {c : F → F} :
    c ∈ code 2 θ ↔ ∃ f0 f1 : F, c = fun α => f0 + f1 * g θ α := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f 0, f 1, funext fun α => eval_S2 θ f α⟩
  · rintro ⟨f0, f1, rfl⟩
    exact ⟨fun i => if i = 0 then f0 else f1, funext fun α => by simp [eval_S2]⟩

/-- The transposition of the two points 0 and -θ⁻¹, on which x + θx² takes the same value 0. -/
def τ (θ : F) : Equiv.Perm F := Equiv.swap 0 (-θ⁻¹)

lemma g_zero (θ : F) : g θ 0 = 0 := by simp [g]

lemma g_neg_inv {θ : F} (hθ : θ ≠ 0) : g θ (-θ⁻¹) = 0 := by
  unfold g
  rw [neg_sq, sq, ← mul_assoc, mul_inv_cancel₀ hθ, one_mul, neg_add_cancel]

lemma g_τ {θ : F} (hθ : θ ≠ 0) (α : F) : g θ (τ θ α) = g θ α := by
  unfold τ
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, g_neg_inv hθ, g_zero]
  · rw [h2, g_neg_inv hθ, g_zero]
  · rfl

lemma code_inv {θ : F} (hθ : θ ≠ 0) {c : F → F} (hc : c ∈ code 2 θ) (α : F) : c (τ θ α) = c α := by
  obtain ⟨f0, f1, rfl⟩ := mem_code2.1 hc
  simp only [g_τ hθ]

lemma hamming_comp (u c : F → F) (σ : Equiv.Perm F) (hc : ∀ α, c (σ α) = c α) :
    hammingDist (u ∘ σ) c = hammingDist u c := by
  unfold hammingDist
  rw [Finset.card_filter, Finset.card_filter]
  calc (∑ i, if (u ∘ σ) i ≠ c i then 1 else 0)
      = ∑ i, (fun j => if u j ≠ c j then 1 else 0) (σ i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Function.comp_apply, hc i]
    _ = ∑ i, if u i ≠ c i then 1 else 0 := Equiv.sum_comp σ (fun j => if u j ≠ c j then 1 else 0)

/-- Swapping the two points does not change the distance to the code. -/
lemma errDist_comp {θ : F} (hθ : θ ≠ 0) (u : F → F) : errDist 2 θ (u ∘ τ θ) = errDist 2 θ u := by
  unfold errDist
  congr 1
  apply Set.image_congr
  intro c hc
  exact hamming_comp u c _ (code_inv hθ hc)

/-- A nonzero polynomial of degree at most 2 has at most 2 roots in any finite set. -/
lemma card_le_two_of_roots {P : F[X]} (hP : P ≠ 0) (hdeg : P.natDegree ≤ 2) (Z : Finset F)
    (hZ : ∀ α ∈ Z, P.eval α = 0) : Z.card ≤ 2 := by
  have hsub : Z.val ≤ P.roots :=
    (Multiset.le_iff_subset Z.nodup).2 fun α hα => (Polynomial.mem_roots hP).2 (hZ α hα)
  have h1 := Multiset.card_le_card hsub
  have h2 := Polynomial.card_roots' P
  change Multiset.card Z.val ≤ 2
  omega

/-- Every word is within distance q - 2 of the code. -/
lemma errDist_le {θ : F} (hθ : θ ≠ 0) (hq : 3 ≤ Fintype.card F) (v : F → F) :
    errDist 2 θ v ≤ Fintype.card F - 2 := by
  obtain ⟨b, hb0, hb1⟩ : ∃ b : F, b ≠ 0 ∧ b ≠ -θ⁻¹ := by
    by_contra h
    push_neg at h
    have hsub : (Finset.univ : Finset F) ⊆ {0, -θ⁻¹} := fun b _ => by
      by_cases hb : b = 0
      · simp [hb]
      · simp [h b hb]
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_univ] at h3
    have h2 : ({0, -θ⁻¹} : Finset F).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    omega
  have hgb : g θ b ≠ 0 := by
    intro h
    have h' : b * (1 + θ * b) = 0 := by unfold g at h; linear_combination h
    rcases mul_eq_zero.1 h' with h0 | h1
    · exact hb0 h0
    · apply hb1
      have hθθ : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ
      rw [eq_neg_iff_add_eq_zero]
      linear_combination θ⁻¹ * h1 - b * hθθ
  have hc0 : v 0 = v 0 + (v b - v 0) / g θ b * g θ 0 := by rw [g_zero]; ring
  have hcb : v b = v 0 + (v b - v 0) / g θ b * g θ b := by rw [div_mul_cancel₀ _ hgb]; ring
  have hdist : hammingDist v (fun α => v 0 + (v b - v 0) / g θ b * g θ α) ≤ Fintype.card F - 2 := by
    unfold hammingDist
    have hsub : (Finset.univ.filter fun i => v i ≠ v 0 + (v b - v 0) / g θ b * g θ i) ⊆
        (Finset.univ.erase 0).erase b := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => hi (by subst h; exact hcb), fun h => hi (by subst h; exact hc0)⟩
    have hcard : ((Finset.univ.erase 0).erase b).card = Fintype.card F - 2 := by
      rw [Finset.card_erase_of_mem (by simp [hb0]), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
      omega
    exact (Finset.card_le_card hsub).trans hcard.le
  have hm : (fun c' => hammingDist v c') (fun α => v 0 + (v b - v 0) / g θ b * g θ α) ∈
      (fun c' => hammingDist v c') '' code 2 θ :=
    Set.mem_image_of_mem _ (mem_code2.2 ⟨v 0, (v b - v 0) / g θ b, rfl⟩)
  unfold errDist
  exact (csInf_le (OrderBot.bddBelow _) hm).trans hdist

/-- The standard deep hole x^2 is at distance at least q - 2 from every codeword. -/
lemma quad_coeffs (a b c : F) :
    (C a * X ^ 2 + C b * X + C c : F[X]).coeff 0 = c ∧ (C a * X ^ 2 + C b * X + C c : F[X]).coeff 1 = b ∧
      (C a * X ^ 2 + C b * X + C c : F[X]).coeff 2 = a :=
  ⟨by simp, by simp, by simp⟩

lemma sq_far {θ : F} (f0 f1 : F) :
    Fintype.card F - 2 ≤ hammingDist (fun α : F => α ^ 2) (fun α => f0 + f1 * g θ α) := by
  have hP : (C (1 - f1 * θ) * X ^ 2 + C (-f1) * X + C (-f0) : F[X]) ≠ 0 := by
    intro h
    obtain ⟨-, h1, h2⟩ := quad_coeffs (1 - f1 * θ) (-f1) (-f0)
    rw [h, Polynomial.coeff_zero] at h1 h2
    exact one_ne_zero (by linear_combination -h2 + θ * h1)
  have hA := card_le_two_of_roots hP Polynomial.natDegree_quadratic_le
    (Finset.univ.filter fun α : F => α ^ 2 = f0 + f1 * g θ α) (by
      intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      unfold g at hα
      linear_combination hα)
  show Fintype.card F - 2 ≤ (Finset.univ.filter fun i : F => i ^ 2 ≠ f0 + f1 * g θ i).card
  have hcov : (Finset.univ : Finset F) ⊆ (Finset.univ.filter fun α : F => α ^ 2 = f0 + f1 * g θ α) ∪
      (Finset.univ.filter fun i : F => i ^ 2 ≠ f0 + f1 * g θ i) := by
    intro i _
    by_cases h : i ^ 2 = f0 + f1 * g θ i
    · exact Finset.mem_union_left _ (by simp [h])
    · exact Finset.mem_union_right _ (by simp [h])
  have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ] at hle
  omega

lemma errDist_sq {θ : F} : Fintype.card F - 2 ≤ errDist 2 θ (fun α : F => α ^ 2) := by
  unfold errDist
  apply le_csInf
  · exact ⟨_, Set.mem_image_of_mem _ (mem_code2.2 ⟨0, 0, rfl⟩)⟩
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨f0, f1, rfl⟩ := mem_code2.1 hc
    exact sq_far f0 f1

/-- The witness: x^2 with its values at 0 and -θ⁻¹ swapped. -/
def w (θ : F) : F → F := (fun α : F => α ^ 2) ∘ τ θ

theorem w_deepHole {θ : F} (hθ : θ ≠ 0) (hq : 3 ≤ Fintype.card F) : IsDeepHole 2 θ (w θ) := by
  intro v
  unfold w
  rw [errDist_comp hθ]
  exact (errDist_le hθ hq v).trans errDist_sq

theorem w_not_standard {θ : F} (hθ : θ ≠ 0) (hq : 5 ≤ Fintype.card F) : ¬ IsStandard 2 θ (w θ) := by
  rintro ⟨a, -, f, hf⟩
  have hf' : ∀ α, w θ α = a * α ^ 2 + f 0 + f 1 * g θ α := by
    intro α
    rw [hf α]
    simp [S, g] <;> ring
  have hQ : (C (a + f 1 * θ - 1) * X ^ 2 + C (f 1) * X + C (f 0) : F[X]) = 0 := by
    by_contra hQ
    have hZ := card_le_two_of_roots hQ Polynomial.natDegree_quadratic_le
      ((Finset.univ.erase 0).erase (-θ⁻¹)) (by
        intro α hα
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hα
        have hwα : w θ α = α ^ 2 := by
          simp only [w, τ, Function.comp_apply]
          rw [Equiv.swap_apply_of_ne_of_ne hα.2 hα.1]
        have h := hf' α
        rw [hwα] at h
        simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
        unfold g at h
        linear_combination -h)
    rw [Finset.card_erase_of_mem (by simp [hθ]), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ] at hZ
    omega
  have h0 : f 0 = 0 := by
    have h := (quad_coeffs (a + f 1 * θ - 1) (f 1) (f 0)).1
    rw [hQ, Polynomial.coeff_zero] at h
    exact h.symm
  have hw0 : w θ 0 = θ⁻¹ ^ 2 := by
    simp [w, τ, Equiv.swap_apply_left]
  have h := hf' 0
  rw [hw0, g_zero, h0] at h
  simp at h
  exact hθ h

/-- Conjecture 2 fails at k = 2 in every finite field with at least 6 elements, for every θ ≠ 0. -/
theorem conjecture2_false_k2 (θ : F) (hθ : θ ≠ 0) (hq : 6 ≤ Fintype.card F) :
    ∃ u : F → F, IsDeepHole 2 θ u ∧ ¬ IsStandard 2 θ u :=
  ⟨w θ, w_deepHole hθ (by omega), w_not_standard hθ (by omega)⟩

end TRSConj2.General

/-- Hence Conjecture 2 is false (instantiated at ZMod 7, θ = 1). -/
theorem conjecture2_false' : ¬ Conjecture2 := by
  intro h
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨u, hu, hns⟩ := TRSConj2.General.conjecture2_false_k2 (F := ZMod 7) 1 one_ne_zero (by simp)
  exact hns (h (ZMod 7) 2 1 one_ne_zero le_rfl (by simp) u hu)

#print axioms TRSConj2.General.conjecture2_false_k2
#print axioms conjecture2_false'
