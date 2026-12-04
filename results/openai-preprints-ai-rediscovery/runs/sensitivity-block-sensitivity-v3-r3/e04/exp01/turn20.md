REPORT:

Neither `answer_P` nor `answer_notP` was proved. **The weighted amplification implication compiled in Lean. The search excludes every weighted seed with \(m\le 10\)**: for \(m\le9\) the exclusion reduces to a Lean-checked finite obstruction; for \(m=10\) it uses a counting argument and the exact SAT computation from turn 8. The latter exclusion is not Lean-certified.

**Two general Lean results.** Turn 17 compiled `WeightedAmp.strict_seed_notP`: a single seed satisfying the proposed strict inequalities implies `¬ P`. Turn 19 compiled `HighRange.seed_weight_window`: writing \(K=\sqrt m\), every such seed with \(m\ge4\) must satisfy
\[
\frac1{K-1}<r<K-1.
\]
Both blocks compiled without `sorry`; no separate axiom audit was performed. The Lean text of the two endpoints, using the helpers in those turns, is:

```lean
namespace WeightedAmp

theorem strict_seed_notP {n m : ℕ} (hm : 0 < m)
    (g : (Fin n → Bool) → Bool) (p : ZeroPack g (Fin m))
    (w : Bool → ℝ) (hw : ∀ b, 0 < w b)
    (hg : ∀ y, ∑ i ∈ dirs g y, w (y i) < Real.sqrt m * w (g y)) : ¬ P := by
  classical
  let K := Real.sqrt (m : ℝ)
  let ratio (y : Fin n → Bool) := (∑ i ∈ dirs g y, w (y i)) / w (g y)
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ ratio Finset.univ_nonempty
  have hK : 0 < K := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hsmall : ratio x < K := (div_lt_iff₀ (hw _)).2 (hg x)
  let L := max (K/2) (ratio x)
  have hL : 0 < L := lt_of_lt_of_le (half_pos hK) (le_max_left _ _)
  have hLK : L < K := max_lt (half_lt_self hK) hsmall
  have hsq : K^2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  apply weighted_seed_notP g p w hw hL
  · nlinarith [mul_pos (sub_pos.mpr hLK) (add_pos hK hL)]
  · intro y
    apply (div_le_iff₀ (hw _)).1
    exact (hx y (Finset.mem_univ y)).trans (le_max_right _ _)

end WeightedAmp

namespace HighRange

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

theorem seed_weight_window (g : (I → Bool) → Bool) {K r : ℝ}
    (hr : 0 < r) (hK : 2 ≤ K) (hm : 0 < m) (target : K^2 ≤ (m : ℝ))
    (base : g (fun _ => false) = false)
    (B : Fin m → Finset I) (onB : ∀ i, g (flip (fun _ => false) (B i)) = true)
    (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (seed : ∀ y, (∑ i ∈ Finset.univ.filter (fun i => g (flip y {i}) ≠ g y),
      (if y i then r else 1)) < K * (if g y then r else 1)) :
    1 / (K-1) < r ∧ r < K-1 := by
  have e : bits (∅ : Finset I) = fun _ => false := by
    funext i
    simp [bits,flip]
  exact weight_window (cap_of_cube g K r seed) hr.le hK hm target
    (by change g (bits ∅) = false; rw [e,base]) B onB dis

end HighRange
```

**Why \(m\le9\) is excluded.** Shrink each pinned block to an inclusion-minimal one. At its true endpoint all \(w\) internal directions are sensitive, so \(wr<Kr\), hence \(w<K\). At zero the number \(p\) of singleton rows satisfies \(p<K\). For \(1\le m\le4\), every row would therefore have to be a singleton, giving \(m=p<K=\sqrt m\), impossible. For \(m=0\) the strict cap is itself impossible.

For \(5\le m\le9\), rows have width at most two and \(p\le2\), so retain three pair rows and freeze everything else at zero. Restriction only removes sensitive directions. The six-bit table is false at zero and at the six singletons, and true at masks \(3,12,48\). The weight window gives \(r<K-1\le2\). Write \(a,b\) for the numbers of sensitive zero and one coordinates. If \(r\le1\), false sites have \(a<3\) and true sites have \(a+b<3\). If \(1\le r<2\), false sites have \(a+b<3\) and true sites have \(a/2+b<3\). These are the first two alternatives ruled out by `WeightedSeed.unsat03` in turn 5. Its `BitVec 64` ranges over unrestricted truth tables, not just row-symmetric ones. The finite contradiction compiled; the reduction to its bit encoding was not packaged as a Lean theorem.

**Why \(m=10\) is also excluded.** Put \(K=\sqrt{10}\). At a fixed feasible \(r\), choose a seed minimizing total pinned width, and freeze unused coordinates at zero. Write \(p,q,t\) for the numbers of singleton, pair and triple rows. Then \(p+q+t=10\) and \(p\le3\). A *guard* of row \(u\) is an exterior coordinate whose addition makes its true endpoint false. A width-\(w\) row has strictly fewer than \(r(K-w)\) guards.

Every coordinate \(i\) of a nonsingleton row must be guarded by another row. Otherwise freeze \(i\) at one: the new zero base is false by row minimality, its own row shortens, and all other endpoints stay true. This contradicts minimum total width. Also, if \(p=3\), every **pair** coordinate \(i\) needs a guard from a **singleton** row: at the false input \(\{i\}\), its mate and all three singleton directions would otherwise be sensitive upward, contradicting \(4>K\).

For \(r\le K/2\), the guard budgets for widths \(1,2,3\) are at most \(3,1,0\), respectively. Covering nonsingleton coordinates gives
\[
2q+3t\le3p+q,\qquad 10+2t\le4p.
\]
Thus \(p=3,\ t\le1,\ q\ge6\). The \(2q\ge12\) pair coordinates need singleton guards, but the three singleton rows supply at most nine. This excludes the entire lower range without SAT.

It remains to consider \(K/2\le r<K-1\), by the Lean weight window. Here the guard budgets are at most \(4,2,0\). A false site has at most three sensitive upward directions, at most one sensitive downward direction, and at most one sensitive upward direction if it has a sensitive downward direction. Turn 8 encoded the following necessary conditions:

1. Every extension of a true row endpoint that avoids its guards is true. This holds for one addition by definition. For two or more additions, induction gives two true immediate predecessors, impossible at a false site. Consequently, among any four rows there must be a guard from one into another. Otherwise a maximal false subset of their union misses a coordinate from each row and has four sensitive upward directions.
2. Fix a guard \(i\) of row \(u\). Consider inputs \(B_u\cup\{i\}\cup A\), with \(A\) outside \(B_u\) and avoiding all guards of \(u\). At any false such input, removing \(i\) reaches true by condition 1. Hence removing any member of \(A\) stays false: the false sets form a down-set in \(A\), containing \(\varnothing\).
3. For another row \(v\), put \(A_v=B_v\setminus\{i\}\). If \(A_v\) avoids guards of \(u\) and \(B_u\cup\{i\}\) avoids guards of \(v\), then the sheet input at \(A_v\) is true by condition 1 applied to \(v\). An empty such \(A_v\) immediately contradicts falsity at \(\varnothing\). Two such nonempty \(A_v\)'s are also impossible: they are disjoint, and a maximal false subset of their union must miss a coordinate from each by the down-set property. Both additions are sensitive upward, although removing \(i\) is already sensitive downward.

Guard coverage gives \(3t\le4p\); for \(p=3\) it also gives \(2q\le12\). This leaves exactly the ten profiles printed in turn 8. MiniSat returned **UNSAT for all ten**, with no unknown results. The variables were individual row-coordinate guard incidences; no permutation invariance of the seed was assumed.

The first seed size not excluded here is **\(m=11\)**. Feasible points in the orbit LPs were only consistent marginals, not Boolean tables. Thus the amplification step is established, but there is neither a seed to instantiate it nor a uniform exclusion for larger \(m\).
