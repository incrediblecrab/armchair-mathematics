REPORT:

**Neither `answer_P` nor `answer_notP` was proved. The circulation test succeeded on all 81 nontrivial strong classes through order five, and on all 4,232 strong classes of order six.** No obstruction to the cycle-mixture restriction was found.

| Order | Strong classes | One cycle suffices | Mixture needed | Strong labelled graphs |
|---:|---:|---:|---:|---:|
| 2 | 0 | 0 | 0 | 0 |
| 3 | 1 | 1 | 0 | 2 |
| 4 | 4 | 4 | 0 | 66 |
| 5 | 76 | 75 | 1 | 7,998 |
| 6 | 4,232 | 4,190 | 42 | 2,895,570 |

**What the computation certifies.** Turn 1 gives an integer arc flow for each of the 81 requested classes. Each was checked for nonnegativity, positive total mass, equal incoming and outgoing margins \(y\), and \(M^\top y\le0\). Dividing by \(\sum_i y_i\) gives the requested rational normalization. Turn 3 independently enumerated simple cycles, so “mixture needed” means that *every* individual cycle indicator failed a column inequality. The LP solver only proposed mixtures; their arc support, balance, and column inequalities were rechecked with integer arithmetic. These are exact computational results, not Lean enumeration theorems.

The unique five-vertex exception to a *single* cycle has entrance \(0\), exit \(4\), and an internal directed triangle on \(1,2,3\). Take one copy of each \(0\to i\to4\to0\). The resulting margin is \((3,1,1,1,3)\), with \(M^\top y=0\). For every other nontrivial strong class through order five, a certificate can be recovered without an LP: enumerate simple cycles \(C\) and take the first for which \(\sum_{i\in C}M_{ij}\le0\) for every \(j\).

These certificates exclude bad blow-ups of **every nonempty template through order six**, not just the strong ones. Choose a sink strong component. If it is a singleton, its clones are sinks. Otherwise both neighborhoods of every clone over the component stay inside its blow-up. If all its rows had positive gap for clone counts \(x\), then \(0<y^\top Mx=(M^\top y)^\top x\le0\).

**A Lean-checked limitation: the number of cycles cannot be bounded by a constant.** Turn 6 compiled `RingArms.dual_iff`, `RingArms.circulation_iff`, and `RingArms.blowup_good` without `sorry`. For \(m\ge3\), replace the internal triangle above by a directed \(m\)-cycle, keeping every entrance-to-arm and arm-to-exit edge and the exit-to-entrance edge. Every nonzero rational circulation dual requires **all \(m\) distinct entrance–arm–exit triangles**.

Here is why. Let \(a,b\) be the entrance and exit margins, \(t_i\) the arm margins, \(T=\sum_i t_i\), and \(p\) the predecessor permutation of the internal cycle. The column inequalities are exactly
\[
 b-T\le0,\qquad T-a\le0,\qquad
 a-b+t_{p(j)}-t_{p^2(j)}\le0\quad\text{for every }j.
\]
Thus \(a\ge T\ge b\), and \(t_i\le t_{p(i)}\) for every \(i\). Going around the cycle forces every \(t_i\) to equal one value \(c\). The arm inequalities now give \(a\le b\), hence \(a=b=T=mc\). The entrance sends \(mc\) units into arms whose *total* incoming margin is already \(mc\). Nonnegativity therefore forces zero flow on every internal edge. Each arm receives \(c\) from the entrance and sends \(c\) to the exit. For \(c>0\), the only simple cycles in this support are the \(m\) specified triangles, and each must carry weight \(c\). Clearing denominators transfers the checked integer result to rational certificates.

**A further bound, established by argument but not by a completed Lean block:** on \(2k+1\) vertices the *least total mass* of a nonzero integer dual can be \(3^k\). Start with one vertex of weight \(1\). At each step wrap the previous graph between a new entrance and exit as above, retaining every inner edge. Suppose the old integer duals are precisely the multiples of \(w\), with \(M^\top w=0\). For inner margins \(t\), the new inequalities are
\[
 b\le\sum_i t_i\le a,\qquad (M^\top t)_j+a-b\le0.
\]
Since \(a\ge b\), \(t\) is an old dual, hence \(t=cw\). Its old columns are therefore zero, forcing \(a=b=\sum_i t_i\). Conversely, these margins make every new column zero. The primitive positive vector retains its coordinate \(1\) and gains two coordinates each equal to its previous total, so its total triples. At every noninitial stage it is realized by assigning weight \(w_i\) to the outer triangle through inner vertex \(i\). Turn 7's Lean attempt failed in the singleton base case: `by decide` rejected a positivity goal containing a free variable. `NestedTriangles.exponential_dual` is **not** claimed as compiled.

The line remains viable as an **existence** conjecture for nontrivial strong templates. What fails is the shortcut of searching only a fixed number of cycles or polynomially bounded total integer mass. The larger random trials found no separator, but their numerical infeasibility statuses add no exact general conclusion. The missing step is still to produce a circulation dual for an arbitrary strong template, or to exhibit an exact separator for one.

<details>
<summary>Checked Lean text of the principal circulation and blow-up conclusions (definitions and helper proofs in turn 6)</summary>

```lean
theorem circulation_iff {I : Type} [Fintype I] [Nonempty I] (p : Equiv.Perm I)
    (h₁ : ∀ i, p i ≠ i) (h₂ : ∀ i, p (p i) ≠ i)
    (orbit : ∀ i j : I, ∃ n : ℕ, ((p : I → I)^[n]) i = j)
    (f : Mass I) (y : Vtx I → ℤ) :
    (NonnegMass f ∧ Carries p f y ∧
      ∀ v, (∑ u, y u * signedNeighbor (E p) u v) ≤ 0) ↔
    ∃ c : ℤ, 0 ≤ c ∧ y = profile c ∧ f = triangleMass c := by
  classical
  constructor
  · rintro ⟨⟨hne, _, _, hna⟩, ⟨hstart, hback, _, _, hin, hout⟩, hy⟩
    obtain ⟨c, rfl⟩ := (dual_iff p h₁ h₂ orbit y).mp hy
    change (∑ i, f.enter i) = (Fintype.card I : ℤ) * c at hstart
    change f.back = (Fintype.card I : ℤ) * c at hback
    change ∀ i, f.enter i + f.along i = c at hin
    change ∀ i, f.leave i + f.along (p.symm i) = c at hout
    have hsum : (∑ i, f.enter i) + (∑ i, f.along i) = (Fintype.card I : ℤ) * c := by
      calc
        _ = ∑ i, (f.enter i + f.along i) := Finset.sum_add_distrib.symm
        _ = ∑ _i : I, c := Finset.sum_congr rfl fun i _ => hin i
        _ = _ := by simp
    have hz (i : I) : f.along i = 0 := by
      have hle : f.along i ≤ ∑ j, f.along j :=
        Finset.single_le_sum (fun j _ => hna j) (Finset.mem_univ i)
      have := hna i
      omega
    have he (i : I) : f.enter i = c := by simpa only [hz, add_zero] using hin i
    have hl (i : I) : f.leave i = c := by simpa only [hz, add_zero] using hout i
    let i := Classical.choice ‹Nonempty I›
    refine ⟨c, (hne i).trans_eq (he i), rfl, ?_⟩
    calc
      f = ⟨f.enter, f.leave, f.back, f.along⟩ := rfl
      _ = triangleMass c := by simp only [triangleMass, funext he, funext hl, hback, funext hz]
  · rintro ⟨c, hc, rfl, rfl⟩
    refine ⟨?_, ?_, (dual_iff p h₁ h₂ orbit _).mpr ⟨c, rfl⟩⟩
    · refine ⟨fun _ => hc, fun _ => hc, ?_, fun _ => le_rfl⟩
      change 0 ≤ (Fintype.card I : ℤ) * c
      positivity
    · simp [Carries, triangleMass, profile]

theorem blowup_good {I W : Type} [Fintype I] [Nonempty I] [Fintype W]
    (p : I → I) (h₁ : ∀ i, p i ≠ i) (h₂ : ∀ i, p (p i) ≠ i)
    {q : W → Vtx I} (hq : Function.Surjective q) :
    ∃ a : W,
      (firstNeighbors (fun u v => E p (q u) (q v)) a).card ≤
      (secondNeighbors (fun u v => E p (q u) (q v)) a).card := by
  classical
  apply good_of_blowup_dual (oriented p h₁ h₂) hq (profile 1)
  · rintro (_ | (_ | i)) <;> simp [profile]
  · exact ⟨some (some (Classical.choice ‹Nonempty I›)), by simp [profile]⟩
  · intro j
    rw [colForm p h₁ h₂]
    rcases j with _ | (_ | i) <;> simp [profile]
```

</details>
