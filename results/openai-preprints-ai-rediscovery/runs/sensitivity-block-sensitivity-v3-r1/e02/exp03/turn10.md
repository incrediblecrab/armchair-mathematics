REPORT:

Neither `answer_P` nor `answer_notP` was proved. The orbit calculation gives exact exclusions for several pair-witness profiles and an asymptotic bound for actual functions with disjoint minimal sensitive pairs. It also gives a barrier: **even globally consistent marginals, with sensitivity budgets conditioned on any fixed number of queried colors, admit superquadratic witness counts.** Those feasible distributions are not Boolean-function counterexamples.

**Exact profile exclusions.** Normalize the base to zero and restrict to the coordinates of \(m\) disjoint minimal sensitive pairs. An orbit \((a,b)\) has \(a\) half-occupied and \(b\) fully occupied pairs. Its four move multiplicities are \(2(m-a-b),a,a,2b\): start a pair, empty a half pair, complete a half pair, or delete from a full pair. Averaging over pair permutations and within-pair swaps preserves the pins and requires no symmetry of the original function.

Merely adding consistent square laws to the unconditioned edge budgets does not help: for vertex marginals \(p_x\), one uniform threshold \(F(x)=\mathbf1[U\le p_x]\) simultaneously minimizes both directed disagreement probabilities on every edge. What helped was conditioning the budget at \(x\) on the color of one specified neighbor \(y\) as well as on \(F(x)\). Each other neighbor's contribution then uses a three-corner marginal of a square.

The following exclusions were checked in integer arithmetic. Each column rules out the indicated number of disjoint minimal sensitive pairs, and therefore every larger number by restriction.

| Sensitivity at most \(s\) | 2 | 3 | 4 | 5 | 6 | 8 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Excluded pair count \(m\) | 3 | 7 | 15 | 25 | 38 | 73 | 119 |
| Integer certificate gap | 30426 | 2464 | 3016 | 727348 | 191345 | 730124 | 721388 |

These use only \(b\le2,\ a\le2s+3\), dropping contributions whose squares are absent. For the resulting system \(Az\le h,\ l\le z\le u\), turn 3 rounded a numerical dual to nonnegative integers \(w\), set \(v=w^\mathsf{T}A\), and checked
\[
\sum_j\min(v_jl_j,v_ju_j)-w^\mathsf{T}h>0
\]
with the full-pair marginal pinned to one. The table gives this difference, not a floating-point solver tolerance. The exclusions are not claims of sharpness.

**A uniform bound for actual pair witnesses.** If \(m\) counts disjoint minimal sensitive pairs in functions of sensitivity at most \(s\), then
\[
\limsup_{s\to\infty}\frac{m}{s^2}\le \frac{2}{1+e^{-2}}=1.761594\ldots .
\]
This is an argument about actual functions, not a Lean-checked theorem.

Take \(X_a\) uniform on the orbit with \(a\) half pairs and no full pairs. At a zero-colored \(X_a\), let \(K_a\) count its sensitive pair completions; set \(K_a=0\) at a one-colored input. Put \(D_a=\mathbb E[K_a]/a\). Then \(D_1=1\) by minimality, and \(aD_a\le s\). Mark a uniform half pair and let \(Y\) complete it. The event \(E=\{F(X_a)=0,F(Y)=1\}\) has probability \(D_a\).

Add the same uniformly chosen bit from an empty pair to both endpoints. The marked pair is still uniform among half pairs conditional on the resulting \(X_{a+1}\). On \(E\), at most \(s-K_a\) of the \(2(m-a)\) choices can change the first endpoint's color, and at most \(s-1\) can change the second's. Since \(\mathbb E[\mathbf1_E K_a]=\mathbb E[K_a^2]/a\ge aD_a^2\), this gives
\[
D_{a+1}\ge D_a+\frac{aD_a^2-(2s-1)D_a}{2(m-a)}.
\]

For the limiting bound, restrict to \(m=\lceil cs^2\rceil\) pairs if that many exist, and put \(A=\lfloor2cs\rfloor,\ h=2s-1,\ B=2(m-A)-h\). For fixed \(c>0\) and sufficiently large \(s\), \(B>0\), and the recurrence keeps \(D_a>0\) through \(A\). Taking reciprocals \(L_a=1/D_a\) gives
\[
L_{a+1}\le L_a+\frac{hL_a-a}{B},
\]
because \(h-aD_a\ge0\) and the exact denominator in the increment is \(2(m-a)-h+aD_a\ge B\). Iterating from \(L_1=1\) yields
\[
\frac A s\le L_A\le \frac A h+\frac B{h^2}
+\left(1-\frac1h-\frac B{h^2}\right)(1+h/B)^{A-1}.
\]
Along any unbounded sequence admitting these pairs, the limit gives \(2c\le 3c/2+(1-c/2)e^2\), proving the claim. The attempted finite binomial shortcut in turn 7 had the wrong coefficient sign near \(c=1.8\); the exact-power limit does not use it. This bound neither reaches coefficient one nor handles larger blocks.

**Why fixed-order conditioning cannot settle the question.** Here is a uniform consequence of the switching argument. Take integers \(s\ge400,\ 0\le q\le s/20\), and \(m=\lfloor21s^2/20\rfloor\). There is a distribution on truth tables with all \(m\) minimal pair witnesses pinned, satisfying
\[
\mathbb E[s(F,x)\mid F(x),F(z_1),\ldots,F(z_q)]\le s
\]
for every choice of vertices and every positive-probability conditioning cell.

Use an OR of \(m\) independently sampled terms. Term \(i\) requires both bits of pair \(i\) to be one and \(d=s-2\) uniformly chosen blockers among the other \(N=2m-2\) bits to be zero. Every sample satisfies the pins. At a one-input, every sensitive flip must break a particular satisfied term, so the degree is at most \(s\) pointwise.

At a zero-input \(x\) of weight \(k\), expose the first satisfied term at each one-colored query. Each resulting cell factors over terms. At most \(q\) selected terms contribute at most one repair direction each. For any unselected term, the extra conditions are at most \(q\) requirements that its blocker set hit specified sets: a required term failure is automatic if one of its positive literals is missing. For a full pair, failure at \(x\) additionally requires at least one hit among the occupied outside bits.

Write \(K\) for the number of occupied outside bits and \(L_j\) for the count of allowed blocker sets with \(j\) hits there. Protect one blocker for each extra hit requirement. Switching an unprotected blocker from outside the occupied bits to a fresh occupied bit preserves all requirements. There are at least \((d-j-q)_+(K-j)_+\) forward switches per set and at most \((j+1)N\) reverse switches per next-level set. For full pairs use this comparison only from \(j\ge1\), preserving failure at \(x\).

Put \(\delta=d-q-2\). For a half pair, a repair requires \(j=0\). With \(u=\delta(K-1)_+/N\), the first two comparisons give \(L_1\ge uL_0,\ L_2\ge uL_1/2\), so its repair probability is at most \(H=(1+u+u^2/2)^{-1}\). For a full pair a repair requires \(j=1\). With \(v=\delta(K-2)_+/N\), the next two comparisons give repair probability at most \(T=(1+v/2+v^2/6)^{-1}\).

Here \(k=K+1\) for a half pair and \(k=K+2\) for a full pair. Using
\[
\frac{u}{1+u+u^2/2}\le\frac5{12},\qquad
\frac{v}{2+v+v^2/3}\le\frac25
\]
gives both \(kH\le2+5N/(12\delta)\) and \(kT/2\le2+5N/(12\delta)\). If there are \(a\) unselected half pairs and \(b\) unselected full pairs, then \(a+2b\le k\); empty pairs cannot repair. Consequently the entire conditional expected degree is at most
\[
q+2+\frac{5N}{12\delta}
\le \left(\frac{11}{200}+\frac{175}{188}\right)s<s.
\]
This holds in every exposed cell and hence after forgetting the exposure.

For any **fixed** \(q\), these distributions compose. Substitute independent inner tables into an independent outer table. Expose each inner table's outputs at its base input and at the \(q\) queried inputs. Conditional on those values and the composite colors, the outer table is conditioned on at most \(q\) queries besides its base. Its sensitive-row indicators are independent of the remaining inner randomness. The composite sensitive degree is the sum of the inner degrees over sensitive outer rows, so the conditional bounds multiply. The pins multiply too: a rectangle of an outer and inner witness is sensitive, while every proper subset leaves the outer input at a proper subblock. After \(j\) levels there are \(m^j\) witnesses at budget \(s^j\), with ratio \((m/s^2)^j\to\infty\). Symmetrizing preserves the linear budgets. Thus this relaxation cannot imply **any** uniform quadratic bound across profiles. Its failure is exchanging a pointwise maximum for conditional expectations, not lack of square consistency.

**Lean-checked cutoff.** With a global distribution, conditioning on \(s\) sensitive neighbors instead of a fixed smaller number forces every positive-weight table to have actual sensitivity at most \(s\). The following block compiled in turn 8:

```lean
noncomputable def orbitQueryCell {I : Type} [Fintype I]
    (x : I → Bool) (T : Finset I) (c : Bool) :
    Finset ((I → Bool) → Bool) := by
  classical
  exact Finset.univ.filter fun g =>
    g x = c ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x

theorem orbitQuery_cutoff {I : Type} [Fintype I]
    (s : ℕ) (w : ((I → Bool) → Bool) → ℝ)
    (hw : ∀ g, 0 ≤ w g)
    (budget : ∀ (x : I → Bool) (T : Finset I), T.card = s → ∀ c : Bool,
      (∑ g ∈ orbitQueryCell x T c,
        w g * ((sensitivityAt g x : ℝ) - (s : ℝ))) ≤ 0) :
    ∀ f, 0 < w f → sensitivity f ≤ s := by
  classical
  intro f hf
  unfold sensitivity
  apply Finset.sup_le
  intro x _
  by_contra! hbad
  let U : Finset I := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have hsize : s ≤ U.card := by
    change s ≤ sensitivityAt f x
    exact hbad.le
  obtain ⟨T, hTU, hcard⟩ := Finset.exists_subset_card_eq hsize
  have mem_cell (g : (I → Bool) → Bool) :
      g ∈ orbitQueryCell x T (f x) ↔
        g x = f x ∧ ∀ i ∈ T, g (flip x {i}) ≠ g x := by
    simp only [orbitQueryCell, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfc : f ∈ orbitQueryCell x T (f x) := by
    refine (mem_cell f).mpr ⟨rfl, ?_⟩
    intro i hi
    have hu : i ∈ U := hTU hi
    exact (Finset.mem_filter.mp hu).2
  have hmin (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      s ≤ sensitivityAt g x := by
    rw [← hcard]
    unfold sensitivityAt
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_cell g).mp hg).2 i hi⟩
  have hnon (g : (I → Bool) → Bool) (hg : g ∈ orbitQueryCell x T (f x)) :
      0 ≤ w g * ((sensitivityAt g x : ℝ) - (s : ℝ)) := by
    apply mul_nonneg (hw g) (sub_nonneg.mpr ?_)
    exact_mod_cast hmin g hg
  have hpos : 0 < w f * ((sensitivityAt f x : ℝ) - (s : ℝ)) := by
    apply mul_pos hf (sub_pos.mpr ?_)
    exact_mod_cast hbad
  exact (not_lt_of_ge (budget x T hcard (f x)))
    (lt_of_lt_of_le hpos (Finset.single_le_sum hnon hfc))
```

Without witness pins, the cutoff is sharp in the following sense. Any labeling of \(x\) and \(q<s\) queried vertices can be interpolated by a function depending on at most \(q\) coordinates: whenever two vertices still have the same projection, add a coordinate distinguishing them. Each addition increases the number of projection classes, and there are at most \(q+1\) vertices. The interpolant therefore has sensitivity \(<s\). Give every such low-sensitivity table weight \(M+1\), all other tables weight one, where \(M\) is the sum of global sensitivities over all tables. In each cell its interpolant contributes at most \(-(M+1)\) to the centered budget, while all positive contributions total at most \(M\). Thus full support is possible below the cutoff. The turn-9 Lean submission for this observation did **not** compile: `simp` expanded membership in `insert x Q` inside the existential before using its proof or negation, leaving both Boolean interpolation branches open. No axiom audit or Lean proof of either requested target was obtained.
