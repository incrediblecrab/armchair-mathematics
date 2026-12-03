REPORT:
Neither `answer_P` nor `answer_notP` is proved. **The columnwise LP certifies a 13-vertex graph with incomplete interfaces and every surjective blow-up of it. It is not a necessary test:** there is also an 8-vertex graph whose prescribed three-block LP is infeasible, even though three of its vertices give a global dual certificate.

**Positive example.** The quotient is the directed triangle \(A\to B\to C\to A\), with blocks \(A=0,\ldots,3\), \(B=4,\ldots,8\), \(C=9,\ldots,12\). The out-neighbor lists are
```
[4,5,6], [4,7,8], [5,7], [6,7], [9], [10], [11], [12], [9], [0], [1], [2], [3].
```
Use the following integer masses. The last two columns give the mass reaching each target, counting each source once, not once per path. Coordinates use increasing vertex order within the target block.

| Source block | Mass \(m\) | First-neighbor mass in next block | Exact-second mass in following block |
|---|---|---|---|
| \(A\) | \(4,2,2,2\) | \(6,6,6,6,2\) | \(6,6,6,6\) |
| \(B\) | \(3,6,6,6,3\) | \(6,6,6,6\) | \(6,6,6,6\) |
| \(C\) | \(6,6,6,6\) | \(6,6,6,6\) | \(12,12,12,18,6\) |

Thus \(z_i=m|_{H_i}/6\), extended by zero, obeys the quotient budgets \(0,+1,-1\). The all-ones quotient dual lifts. **Unequal masses matter:** a constant mass \(u\) on \(A\) would require \(3u\le1\) at vertex 7 and \(2u\ge1\) at vertex 9. Also, no individual vertex of \(A\) reaches all of \(C\), so this is not an instance of preserving every quotient second-neighbor witness.

**General criterion.** Write \(M_R\) for the signed-neighbor matrix. If \(q\ge0\) is a nonzero quotient dual and each nonnegative, nonzero \(z_i\) satisfies \(z_i^\top M_R(\cdot,b)\le (M_Q)_{i,p(b)}\), then \(y=\sum_i q_i z_i\) is nonzero and \(y^\top M_R\le0\), by multiplying each inequality by \(q_i\) and summing. For any \(x\ge0\), not all entries of \(M_Rx\) can be positive: that would give \(0<y^\top M_Rx\le0\).

For a **mass-one** vector supported on a block, the criterion is sharper. Assume cross-block arcs project to quotient arcs. The row test holds **iff** its own-block columns are nonpositive and every source of positive mass reaches every target in a quotient exact-second block as an exact second. Indeed, the budget there is \(-1\), the least possible signed entry, so a weighted average meets the budget only if every positive-mass term equals \(-1\). A \(+1\) budget is automatic; an external zero-budget column cannot have a positive term. This explains why imposing mass one would wrongly discard the positive example.

A sufficient route test is that the two missing-arc counts in some intermediate block sum to less than the block size. Otherwise stated, if no intermediate works, the two omission sets cover the block. The strict inequality is sharp: in \(H=\{1,2\}\), with just \(0\to1\) and \(2\to3\), the counts sum to \(|H|\) and there is no route from 0 to 3. Internal block arcs are allowed: on an internal column the first-neighbor entry is unchanged by restriction to the block, and every internal exact-second witness remains a witness in the full graph. An internal dual therefore suffices for those columns.

**Obstruction to a universal lift.** Take three independent blocks \(A,B,B'\), arbitrary arcs \(E\subseteq A\times B\), matching arcs \(b\to b'\), and all arcs \(B'\to A\). For masses \(u\) on \(A\), put \(L_b=\sum_{a:E(a,b)}u_a\). The signed column values from \(A\) are exactly \(0\) on \(A\), \(L_b\) at \(b\), and \(-L_b\) at \(b'\): the matching gives the only possible intermediate for reaching \(b'\). The row budgets thus require **exactly** \(L_b=1\) for every \(b\). With two sources and neighborhoods \(\{0,2\},\{1,2\}\), the equations become \(u_0=1,\ u_1=1,\ u_0+u_1=1\). No solution exists, even with signed masses.

This failure is local to the LP. For any edge \(E(a,b)\), put unit masses on \(a,b,b'\). At any \(x\in A\), \(b'\) reaches \(x\) directly and \(b\) reaches it in two steps, so the signed sum is zero. At \(x\in B\) the sum is \(1_{E(a,x)}-1_{\exists k\,E(k,x)}\le0\). At \(x'\in B'\) it is \(1_{b=x}-1_{E(a,x)}\le0\), using \(E(a,b)\). Thus a global dual exists even in the infeasible example. The line is useful for certifying structured families, but one cannot infer a counterexample from a failed interface or assume every prescribed quotient dual lifts block by block.

**Lean status and text.** Turns 2–5 exited successfully. Their proof texts are below, in the supplied wrapper. In turn 7, `MatchedInterface.source_entry`, `row_iff_exact_cover`, and `split_infeasible` elaborated without errors; the file as a whole did **not** compile. The remaining errors were in `triangle_columns`: `norm_num` left conditionals testing equality of distinct `Sum` constructors. The global triangle-dual calculation above is consequently reported as an argument, not as a compiled theorem.

```lean
namespace BlockInterface

open _root_.Problem.Problem

theorem lift {I W : Type} [Fintype I] [Fintype W]
    (Q : I → I → Prop) (R : W → W → Prop) (p : W → I)
    (q : I → ℚ) (z : I → W → ℚ)
    (hq : ∀ i, 0 ≤ q i) (hqpos : ∃ i, 0 < q i)
    (hz : ∀ i a, 0 ≤ z i a) (hzpos : ∀ i, ∃ a, 0 < z i a)
    (hQ : ∀ j, (∑ i, q i * (signedNeighbor Q i j : ℚ)) ≤ 0)
    (hrow : ∀ i b, (∑ a, z i a * (signedNeighbor R a b : ℚ)) ≤
      (signedNeighbor Q i (p b) : ℚ)) :
    ∃ y : W → ℚ, (∀ a, 0 ≤ y a) ∧ (∃ a, 0 < y a) ∧
      ∀ b, (∑ a, y a * (signedNeighbor R a b : ℚ)) ≤ 0 := by
  classical
  refine ⟨fun a => ∑ i, q i * z i a,
    fun a => Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (hz i a)), ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hqpos
    obtain ⟨a, ha⟩ := hzpos i
    exact ⟨a, Finset.sum_pos' (fun j _ => mul_nonneg (hq j) (hz j a))
      ⟨i, Finset.mem_univ _, mul_pos hi ha⟩⟩
  · intro b
    calc
      (∑ a, (∑ i, q i * z i a) * (signedNeighbor R a b : ℚ)) =
          ∑ i, ∑ a, (q i * z i a) * (signedNeighbor R a b : ℚ) := by
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
      _ = ∑ i, q i * (∑ a, z i a * (signedNeighbor R a b : ℚ)) := by
            simp only [Finset.mul_sum, mul_assoc]
      _ ≤ ∑ i, q i * (signedNeighbor Q i (p b) : ℚ) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hrow i b) (hq i))
      _ ≤ 0 := hQ (p b)

theorem weighted_witness {W : Type} [Fintype W]
    (R : W → W → Prop) (y : W → ℚ) (hy : ∀ a, 0 ≤ y a)
    (hpos : ∃ a, 0 < y a)
    (hd : ∀ b, (∑ a, y a * (signedNeighbor R a b : ℚ)) ≤ 0)
    (x : W → ℚ) (hx : ∀ b, 0 ≤ x b) :
    ∃ a, (∑ b, (signedNeighbor R a b : ℚ) * x b) ≤ 0 := by
  classical
  by_contra! h
  obtain ⟨a, ha⟩ := hpos
  have hp : 0 < ∑ i, y i * (∑ b, (signedNeighbor R i b : ℚ) * x b) :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hy i) (h i).le)
      ⟨a, Finset.mem_univ _, mul_pos ha (h a)⟩
  simp_rw [Finset.mul_sum, ← mul_assoc] at hp
  rw [Finset.sum_comm] at hp
  simp_rw [← Finset.sum_mul] at hp
  exact (not_lt_of_ge (Finset.sum_nonpos (fun b _ => mul_nonpos_of_nonpos_of_nonneg
    (hd b) (hx b)))) hp

open scoped Classical in
theorem route_of_missing {W : Type} (R : W → W → Prop)
    (a b : W) (H : Finset W)
    (hm : (H.filter (fun c => ¬ R a c)).card +
      (H.filter (fun c => ¬ R c b)).card < H.card) :
    ∃ c ∈ H, R a c ∧ R c b := by
  classical
  by_contra hn
  have hs : H ⊆ H.filter (fun c => ¬ R a c) ∪ H.filter (fun c => ¬ R c b) := by
    intro c hc
    by_cases hac : R a c
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨hc, fun hcb => hn ⟨c, hc, hac, hcb⟩⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hc, hac⟩))
  exact (Nat.not_le_of_lt hm)
    ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))

end BlockInterface

namespace BlockExample

open _root_.Problem.Problem

def entry {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    [DecidableRel r] (a b : V) : ℤ :=
  (if r a b then 1 else 0) -
    (if b ≠ a ∧ ¬ r a b ∧ ∃ c, r a c ∧ r c b then 1 else 0)

theorem entry_eq {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    [DecidableRel r] (a b : V) : entry r a b = signedNeighbor r a b := by
  classical
  simp [entry, signedNeighbor, firstNeighbors, secondNeighbors]

abbrev I := Fin 3
abbrev W := Fin 13

def Q (i j : I) : Prop := j = i + 1
instance : DecidableRel Q := fun i j => inferInstanceAs (Decidable (j = i + 1))

def p (a : W) : I := if a.val < 4 then 0 else if a.val < 9 then 1 else 2

def rows : W → List W :=
  ![[4,5,6], [4,7,8], [5,7], [6,7], [9], [10], [11], [12], [9], [0], [1], [2], [3]]

def R (a b : W) : Prop := b ∈ rows a
instance : DecidableRel R := fun a b => inferInstanceAs (Decidable (b ∈ rows a))

def mass : W → ℤ := ![4,2,2,2,3,6,6,6,3,6,6,6,6]
def Z (i : I) (a : W) : ℤ := if p a = i then mass a else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificate :
    (∀ i j, Q i j → ¬ Q j i) ∧
    (∀ a b, R a b → Q (p a) (p b)) ∧
    (∀ a, 0 < mass a) ∧
    (∀ i, ∃ a, 0 < Z i a) ∧
    (∀ j, (∑ i, signedNeighbor Q i j) = 0) ∧
    (∀ i b, (∑ a, Z i a * signedNeighbor R a b) ≤ 6 * signedNeighbor Q i (p b)) ∧
    (∀ b, (∑ a, mass a * signedNeighbor R a b) ≤ 0) := by
  simp only [← entry_eq]
  decide

theorem weighted_blowups (T : Type) [Fintype T] (f : T → W) (hf : Function.Surjective f) :
    ∃ a : T,
      (firstNeighbors (fun u v => R (f u) (f v)) a).card ≤
      (secondNeighbors (fun u v => R (f u) (f v)) a).card := by
  obtain ⟨hQ, hmap, hmass, _, _, _, hdual⟩ := certificate
  have asymm (a b : W) (hab : R a b) : ¬ R b a :=
    fun hba => hQ _ _ (hmap _ _ hab) (hmap _ _ hba)
  have hor : IsOriented R := ⟨fun a haa => asymm a a haa haa, fun h => asymm _ _ h⟩
  exact good_of_blowup_dual hor hf mass (fun a => (hmass a).le) ⟨0, hmass 0⟩ hdual

end BlockExample

namespace BlockDense

open _root_.Problem.Problem

def inside {I W : Type} (p : W → I) (R : W → W → Prop) (a b : W) : Prop :=
  p a = p b ∧ R a b

theorem internal_le {I W : Type} [Fintype W] (p : W → I) (R : W → W → Prop)
    {a b : W} (hab : p a = p b) :
    signedNeighbor R a b ≤ signedNeighbor (inside p R) a b := by
  classical
  have hf : b ∈ firstNeighbors (inside p R) a ↔ b ∈ firstNeighbors R a := by
    simp [firstNeighbors, inside, hab]
  have hs : b ∈ secondNeighbors (inside p R) a → b ∈ secondNeighbors R a := by
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨hne, hn, c, hac, hcb⟩
    exact ⟨hne, fun h => hn ⟨hab, h⟩, c, hac.2, hcb.2⟩
  simp only [signedNeighbor, hf]
  split_ifs <;> grind

theorem external_le {I W : Type} [Fintype I] [Fintype W]
    (Q : I → I → Prop) (R : W → W → Prop) (p : W → I)
    (hmap : ∀ a b, p a ≠ p b → R a b → Q (p a) (p b))
    (hpath : ∀ a b, p b ∈ secondNeighbors Q (p a) → ∃ c, R a c ∧ R c b)
    {a b : W} (hab : p a ≠ p b) :
    signedNeighbor R a b ≤ signedNeighbor Q (p a) (p b) := by
  classical
  have hf : b ∈ firstNeighbors R a → p b ∈ firstNeighbors Q (p a) := by
    simpa [firstNeighbors] using hmap a b hab
  have hs : p b ∈ secondNeighbors Q (p a) → b ∈ secondNeighbors R a := by
    intro h
    obtain ⟨c, hac, hcb⟩ := hpath a b h
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨fun e => hab (congrArg p e.symm), fun he => h.2.1 (hmap a b hab he),
      c, hac, hcb⟩
  unfold signedNeighbor
  split_ifs <;> grind

theorem row_of_routes {I W : Type} [Fintype I] [Fintype W]
    (Q : I → I → Prop) (R : W → W → Prop) (p : W → I) (hQ : IsOriented Q)
    (hmap : ∀ a b, p a ≠ p b → R a b → Q (p a) (p b))
    (hpath : ∀ a b, p b ∈ secondNeighbors Q (p a) → ∃ c, R a c ∧ R c b)
    (z : I → W → ℚ) (hz : ∀ i a, 0 ≤ z i a)
    (hoff : ∀ i a, p a ≠ i → z i a = 0) (hnorm : ∀ i, ∑ a, z i a = 1)
    (hint : ∀ b, (∑ a, z (p b) a * (signedNeighbor (inside p R) a b : ℚ)) ≤ 0) :
    ∀ i b, (∑ a, z i a * (signedNeighbor R a b : ℚ)) ≤
      (signedNeighbor Q i (p b) : ℚ) := by
  classical
  intro i b
  by_cases hi : i = p b
  · subst i
    have hdiag : signedNeighbor Q (p b) (p b) = 0 := by
      simp [signedNeighbor, firstNeighbors, secondNeighbors, hQ.loopless]
    calc
      _ ≤ ∑ a, z (p b) a * (signedNeighbor (inside p R) a b : ℚ) := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : p a = p b
        · exact mul_le_mul_of_nonneg_left (by exact_mod_cast internal_le p R ha) (hz _ _)
        · simp [hoff _ _ ha]
      _ ≤ _ := by simpa [hdiag] using hint b
  · calc
      _ ≤ ∑ a, z i a * (signedNeighbor Q i (p b) : ℚ) := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : p a = i
        · have hh := external_le Q R p hmap hpath (a := a) (b := b)
              (fun e => hi (ha.symm.trans e))
          rw [ha] at hh
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (hz _ _)
        · simp [hoff _ _ ha]
      _ = _ := by rw [← Finset.sum_mul, hnorm, one_mul]

end BlockDense

namespace BlockProbability

open _root_.Problem.Problem

open scoped Classical in
theorem code {W : Type} [Fintype W] (R : W → W → Prop) (a b : W) :
    signedNeighbor R a b =
      (if b ∈ secondNeighbors R a then -1 else if R a b then 1 else 0) := by
  classical
  by_cases hs : b ∈ secondNeighbors R a
  · have hn : ¬ R a b := (Finset.mem_filter.mp (show b ∈ Finset.univ.filter
        (fun w => w ≠ a ∧ ¬ R a w ∧ ∃ c, R a c ∧ R c w) from hs)).2.2.1
    simp [signedNeighbor, hs, firstNeighbors, hn]
  · simp [signedNeighbor, hs, firstNeighbors]

theorem tight {W : Type} [Fintype W] (R : W → W → Prop)
    (z : W → ℚ) (hz : ∀ a, 0 ≤ z a) (hnorm : ∑ a, z a = 1) (b : W) :
    (∑ a, z a * (signedNeighbor R a b : ℚ)) ≤ -1 ↔
      ∀ a, 0 < z a → b ∈ secondNeighbors R a := by
  classical
  let t (a : W) := z a * ((signedNeighbor R a b : ℚ) + 1)
  have he : ∑ a, t a = (∑ a, z a * (signedNeighbor R a b : ℚ)) + 1 := by
    simp only [t, mul_add, mul_one, Finset.sum_add_distrib, hnorm]
  have ht (a : W) : 0 ≤ t a := by
    apply mul_nonneg (hz a)
    rw [code]
    split_ifs <;> norm_num
  constructor
  · intro h a ha
    by_contra hb
    have hp : 0 < t a := by
      apply mul_pos ha
      rw [code, if_neg hb]
      split_ifs <;> norm_num
    have hsum : 0 < ∑ c, t c :=
      Finset.sum_pos' (fun c _ => ht c) ⟨a, Finset.mem_univ _, hp⟩
    linarith
  · intro h
    have hzero : ∑ a, t a = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : 0 < z a
      · simp [t, code, h a ha]
      · simp [t, le_antisymm (le_of_not_gt ha) (hz a)]
    linarith

theorem normalized_iff {I W : Type} [Fintype I] [Fintype W]
    (Q : I → I → Prop) (R : W → W → Prop) (p : W → I) (hQ : IsOriented Q)
    (hmap : ∀ a b, p a ≠ p b → R a b → Q (p a) (p b))
    (i : I) (z : W → ℚ) (hz : ∀ a, 0 ≤ z a) (hnorm : ∑ a, z a = 1)
    (hoff : ∀ a, p a ≠ i → z a = 0) :
    (∀ b, (∑ a, z a * (signedNeighbor R a b : ℚ)) ≤
      (signedNeighbor Q i (p b) : ℚ)) ↔
    (∀ b, p b = i → (∑ a, z a * (signedNeighbor R a b : ℚ)) ≤ 0) ∧
    (∀ b, p b ∈ secondNeighbors Q i → ∀ a, 0 < z a → b ∈ secondNeighbors R a) := by
  classical
  have diag : signedNeighbor Q i i = 0 := by
    simp [signedNeighbor, firstNeighbors, secondNeighbors, hQ.loopless]
  constructor
  · intro hr
    constructor
    · intro b hb
      simpa only [hb, diag, Int.cast_zero] using hr b
    · intro b hb
      apply (tight R z hz hnorm b).mp
      simpa only [code Q, if_pos hb, Int.cast_neg, Int.cast_one] using hr b
  · rintro ⟨hin, hsec⟩ b
    by_cases hbi : p b = i
    · simpa only [hbi, diag, Int.cast_zero] using hin b hbi
    by_cases hs : p b ∈ secondNeighbors Q i
    · simpa only [code Q, if_pos hs, Int.cast_neg, Int.cast_one] using
        (tight R z hz hnorm b).mpr (hsec b hs)
    rw [code Q, if_neg hs]
    split_ifs with hfirst
    · simp only [Int.cast_one]
      calc
        _ ≤ ∑ a, z a * 1 := by
          apply Finset.sum_le_sum
          intro a _
          apply mul_le_mul_of_nonneg_left _ (hz a)
          rw [code R]
          split_ifs <;> norm_num
        _ = 1 := by simpa using hnorm
    · simp only [Int.cast_zero]
      apply Finset.sum_nonpos
      intro a _
      by_cases hai : p a = i
      · have hn : ¬ R a b := fun hab => hfirst (hai ▸ hmap a b
            (fun he => hbi (he.symm.trans hai)) hab)
        apply mul_nonpos_of_nonneg_of_nonpos (hz a)
        rw [code R]
        split_ifs <;> simp_all
      · simp [hoff a hai]

end BlockProbability
```
