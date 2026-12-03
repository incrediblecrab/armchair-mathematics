REPORT:

**Neither `answer_P` nor `answer_notP` was proved.** The exact searches exclude every strict gain from the proposed graph gate on six or seven vertices. On eight vertices, only \(D=13\) and \(D=15\) remain unresolved. No surviving candidate was verified to be a Boolean function of the required degree.

| Vertices | Edge variables \(n\) | Odd \(D\) excluded by computation | Odd \(D\) still eligible |
|---:|---:|---|---|
| 6 | 15 | 1, 3, 5, 7, 9 | none |
| 7 | 21 | 1, 3, 5, 7, 9, 11, 13 | none |
| 8 | 28 | 1, 3, 5, 7, 9, 11, 17 | 13, 15 |

These are **computational exclusions for vertex-relabeling-invariant graph properties**, not Lean proofs about arbitrary Boolean functions. Neither balance nor complement antisymmetry was imposed on \(f\).

**How the exclusions work.** Put \(b=(1+f)/2\), let \(L_k\) count labeled \(k\)-edge graphs with \(b=1\), and write \(w_k=1+n-2k\). The gain numerator, with denominator \(2^n\), is
\[
N_f=2\sum_k w_kL_k-2^n.
\]
Without any degree restriction its maximum is \(\sum_k\binom nk|w_k|\), respectively \(102960,\ 7759752,\ 1163381400\) in the three rows. Thus every odd \(D\) above the listed range is already impossible.

If \(a_J\) is the integer Newton coefficient of \(b\) on edge set \(J\), then
\[
\sum_k L_kz^k=\sum_J a_Jz^{|J|}(1+z)^{n-|J|}.
\]
Indeed, the monomial indexed by \(J\) contributes once for each graph containing \(J\). Degree at most \(D\) therefore forces divisibility by \((1+z)^{n-D}\). Also, \(L_k\) must be a subset sum of the actual orbit sizes on layer \(k\), and \(\sum_{|J|=j}a_J\) must be divisible by the gcd of the layer-\(j\) orbit sizes. The searches used these necessary conditions and the exact strict threshold \(N_f\ge 1+\lfloor 2^n\sqrt D\rfloor\).

The two eight-vertex exclusions that needed more than these layer tests were:

- **\(D=9\).** On an input fixed by a \(p\)-cycle, nonfixed Newton monomials cancel in groups of \(p\) modulo \(p\). For \(p=5,7\), after fixing the individual fringe edges, the restriction is affine in the variables for the \(p\)-edge orbits, since \(2p>9\). A Boolean-valued affine function over either field is constant or depends on one variable: two nonzero increments from value zero would both be \(1\), giving the forbidden value \(2\); the argument from value one is identical with signs reversed. Enforcing the cycle symmetries left 16 assignments on 64 graph orbits. Exactly one assignment and layer profile passed the gain test, with gain \(49/16>3\).
  
  That profile is **not realizable**. Give an adjacent pair of edges weight \(5\) and a disjoint pair weight \(-4\), and let \(h(H)\) be the sum of pair weights inside \(H\). The weights incident to any edge sum to \(12\cdot5-15\cdot4=0\), so \(h(H^c)=h(H)\). For a Newton monomial \(J\), the pair-weight sums inside, straddling, and outside \(J\) are \(h(J),-2h(J),h(J)\). Consequently its \(h\)-weighted layer polynomial is \(h(J)z^{|J|}(1+z)^{28-|J|-2}\). Applied to \(b(H)+1-b(H^c)\), this makes the weighted layer polynomial \(z^2(1+z)^{17}\) times an antisymmetric polynomial of degree at most seven. Its layer values at \(k=2,3,4,5\) determine the rest. There were 1,760 possible tuples at those four layers; the necessary orbit-mass and moment constraints at layer 10 left three, and layer 9 rejected all three.
- **\(D=11\).** The joint \(5\)- and \(7\)-cycle Newton constraints left 68 assignments. Fixing the first and last three layer counts gave 272 compatible cases, each with six remaining integer coefficients in the quotient by \((1+z)^{17}\). All 272 were exhausted in 37,031 search nodes, with no passing profile. Floating-point pivoting selected useful inequalities; rejection used integer bounds.

**Where the search stopped.** At \(D=13\), a partial enumeration found 5,737,780 layer-profile/pin pairs passing the exact shell tests; 1,723,386 also passed the mod-8 projection. These are counts of *necessary-condition witnesses*, not functions. The three individual examples from turn 10 were all refuted: two modulo four, and the third by an integer linear functional required to vanish whose maximum compatible with its shell masses and forced bits was \(-1063160892988740\). At \(D=15\), 23,708 joint \(5\)- and \(7\)-cycle pin patterns survived. One narrower search was exhaustive: among eight-vertex properties determined by edge count, number of odd-degree vertices, and parity of triangle count, **only the two constants** have degree at most 15.

**Lean status.** Turn 19's `GraphGate.coeff`, `GraphGate.boolean`, `GraphGate.balanced`, and `GraphGate.degree_le` had no reported elaboration errors. The coefficient identity says precisely that an odd-cardinality mask retains its coefficient without the new coordinate, while an even-cardinality mask retains it with the new coordinate inserted. The checked balance and degree proof texts, in that block's context, were:

```lean
theorem balanced (f : Cube ι → ℝ) : fourierCoeff (gate f) ∅ = 0 := by
  simpa [mask] using coeff f false ∅

theorem degree_le (f : Cube ι → ℝ) (D : ℕ) (hD : Odd D) (hf : fourierDegree f ≤ D) :
    fourierDegree (gate f) ≤ D := by
  classical
  unfold fourierDegree
  apply Finset.sup_le
  intro s hs
  obtain ⟨b,t,rfl⟩ := mask_cases s
  have h := (Finset.mem_filter.mp hs).2
  rw [coeff] at h
  have ht : fourierCoeff f t ≠ 0 := (mul_ne_zero_iff.mp h).2
  have hc : t.card ≤ fourierDegree f := by
    unfold fourierDegree
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
  have hd := hc.trans hf
  cases b with
  | false => simpa [mask] using hd
  | true =>
    rw [mask_true_card]
    have hne : t.card ≠ D := by
      intro he
      apply h
      simp [he, hD.neg_one_pow]
    omega
```

The **full Lean block did not compile**: the sole remaining error was in `GraphGate.gain`, identifying the mapped singleton with `{some i}`. The coefficient identity gives the mathematical gain formula directly: the new singleton coefficient is \(\widehat f(\varnothing)\), and each old singleton coefficient is unchanged. An explicit mask equality is the targeted Lean repair, **not rerun**:

```lean
  have h₁ (i : ι) : fourierCoeff (gate f) {some i} = fourierCoeff f {i} := by
    have hm : mask false ({i} : Finset ι) = {some i} := by
      simp [mask, emb] <;> rfl
    simpa [hm] using coeff f false ({i} : Finset ι)
```

The graph-gate line remains open, but **shell enumeration alone is not a promising discriminator at \(D=13\)**. The unresolved issue is whether one assignment of actual Boolean orbit bits can satisfy the nonradial Newton equations and attain strict gain simultaneously.
