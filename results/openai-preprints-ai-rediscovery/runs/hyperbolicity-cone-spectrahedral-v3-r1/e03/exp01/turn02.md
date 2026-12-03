```lean
open Polynomial
open scoped BigOperators

private theorem hp_prod_bound (z : ℂ) (hz : 0 ≤ z.im) (s : Multiset ℂ)
    (hs : ∀ a ∈ s, a.im ≤ 0) :
    z.im ^ s.card ≤ ‖(s.map (fun a => z - a)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have ht := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    have hza : z.im ≤ ‖z - a‖ := calc
      z.im ≤ (z - a).im := by simp only [Complex.sub_im]; linarith
      _ ≤ |(z - a).im| := le_abs_self _
      _ ≤ _ := Complex.abs_im_le_norm _
    simpa [pow_succ, mul_comm] using mul_le_mul hza ht (pow_nonneg hz _) (norm_nonneg _)

private theorem hp_monic_eval_bound (q : Polynomial ℂ) (hm : q.Monic)
    (h : ∀ w : ℂ, q.eval w = 0 → w.im ≤ 0) (z : ℂ) (hz : 0 ≤ z.im) :
    z.im ^ q.roots.card ≤ ‖q.eval z‖ := by
  have hr := hp_prod_bound z hz q.roots (fun a ha => h a (Polynomial.mem_roots.mp ha).2)
  rw [(IsAlgClosed.splits q).eval_eq_prod_roots, hm.leadingCoeff, one_mul]
  exact hr

#check Polynomial.Splits.natDegree_eq_card_roots
#check Polynomial.natDegree_eq_card_roots
#check Polynomial.le_cauchyBound
#check Polynomial.norm_le_cauchyBound_of_isRoot
#check Polynomial.cauchyBound
#check IsCompact.isClosed_proj
#check IsClosedMap
#check isClosedMap_fst_of_compactSpace
#check IsCompact.isClosedMap_fst
#check IsCompact.isCompact_univ
#check isCompact_closedBall
#check IsClosed.preimage
#check isClosed_iInter
#check isClopen_iff
#check IsClopen.eq_univ
#check isPreconnected_iff_preconnectedSpace
#check Set.Icc.instPreconnectedSpace
#check Continuous.exists_forall_le
#check IsCompact.exists_isMaxOn
```
