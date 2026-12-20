import TwistedRS.Defs

/-! The explicit witness (0, 0, 6, 3, 1, 3, 1) at q = 7, k = 2, θ = 1, checked by the kernel; proofs unchanged from the file compiled in lean-sandbox run 50562262939. -/

open Polynomial

instance fact_prime_seven' : Fact (Nat.Prime 7) := ⟨by norm_num⟩

open TRSConj2

namespace TRSConj2.Q7

abbrev F7 := ZMod 7

/-- The witness: `u = (u(0), …, u(6)) = (0, 0, 6, 3, 1, 3, 1)`. -/
def u (α : F7) : F7 :=
  if α = 0 then 0 else if α = 1 then 0 else if α = 2 then 6 else if α = 3 then 3
  else if α = 4 then 1 else if α = 5 then 3 else 1

lemma eval_S (f : ℕ → F7) (α : F7) : (S 2 (1 : F7) f).eval α = f 0 + f 1 * (α + α ^ 2) := by
  simp [S] <;> ring

lemma code_iff (c : F7 → F7) :
    c ∈ code 2 (1 : F7) ↔ ∃ f0 f1 : F7, c = fun α => f0 + f1 * (α + α ^ 2) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f 0, f 1, funext fun α => eval_S f α⟩
  · rintro ⟨f0, f1, rfl⟩
    refine ⟨fun i => if i = 0 then f0 else f1, funext fun α => ?_⟩
    simp [eval_S]

/-- Every codeword is at distance at least 5 = q - k from `u` (49 codewords, checked by the kernel). -/
lemma far : ∀ f0 f1 : F7, 5 ≤ hammingDist u (fun α => f0 + f1 * (α + α ^ 2)) := by
  decide +kernel

/-- Two agreeing coordinates bound the Hamming distance by 5. -/
lemma dist_le_of_agree (v c : F7 → F7) (h0 : v 0 = c 0) (h1 : v 1 = c 1) : hammingDist v c ≤ 5 := by
  unfold hammingDist
  have key : ∀ i : F7, i = 0 ∨ i = 1 ∨ i ∈ ({2, 3, 4, 5, 6} : Finset F7) := by decide
  have hsub : (Finset.univ.filter fun i => v i ≠ c i) ⊆ ({2, 3, 4, 5, 6} : Finset F7) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases key i with rfl | rfl | h
    · exact absurd h0 hi
    · exact absurd h1 hi
    · exact h
  exact (Finset.card_le_card hsub).trans (by decide)

/-- Every word is within distance 5 of the code. -/
lemma near (v : F7 → F7) : ∃ f0 f1 : F7, hammingDist v (fun α => f0 + f1 * (α + α ^ 2)) ≤ 5 := by
  refine ⟨v 0, (v 1 - v 0) * 4, dist_le_of_agree _ _ (by simp) ?_⟩
  show v 1 = v 0 + (v 1 - v 0) * 4 * (1 + 1 ^ 2)
  have h : (4 : F7) * (1 + 1 ^ 2) = 1 := by decide
  linear_combination (v 0 - v 1) * h

lemma errDist_le (v : F7 → F7) : errDist 2 (1 : F7) v ≤ 5 := by
  obtain ⟨f0, f1, h⟩ := near v
  have hm : (fun c => hammingDist v c) (fun α => f0 + f1 * (α + α ^ 2)) ∈
      (fun c => hammingDist v c) '' code 2 (1 : F7) :=
    Set.mem_image_of_mem _ ((code_iff _).2 ⟨f0, f1, rfl⟩)
  unfold errDist
  exact (csInf_le (OrderBot.bddBelow _) hm).trans h

lemma errDist_u : errDist 2 (1 : F7) u = 5 := by
  apply le_antisymm (errDist_le u)
  unfold errDist
  apply le_csInf
  · exact ⟨_, Set.mem_image_of_mem _ ((code_iff _).2 ⟨0, 0, rfl⟩)⟩
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨f0, f1, rfl⟩ := (code_iff c).1 hc
    exact far f0 f1

theorem u_deepHole : IsDeepHole 2 (1 : F7) u := fun v => by
  rw [errDist_u]; exact errDist_le v

/-- `u` is not the evaluation vector of any polynomial of degree at most 2. -/
lemma not_quadratic : ∀ A B D : F7, ∃ α : F7, u α ≠ A * α ^ 2 + B * α + D := by
  decide +kernel

theorem u_not_standard : ¬ IsStandard 2 (1 : F7) u := by
  rintro ⟨a, -, f, hf⟩
  obtain ⟨α, hα⟩ := not_quadratic (a + f 1) (f 1) (f 0)
  apply hα
  rw [hf α]
  simp [S] <;> ring

end TRSConj2.Q7

/-- Fang–Xu–Zhu Conjecture 2 is false: at q = 7, k = 2, θ = 1 the word (0,0,6,3,1,3,1) is a non-standard deep hole. -/
theorem conjecture2_false : ¬ Conjecture2 := by
  intro h
  exact TRSConj2.Q7.u_not_standard
    (h (ZMod 7) 2 1 one_ne_zero le_rfl (by simp) TRSConj2.Q7.u TRSConj2.Q7.u_deepHole)

#print axioms conjecture2_false
#print axioms TRSConj2.Q7.u_deepHole
#print axioms TRSConj2.Q7.u_not_standard
