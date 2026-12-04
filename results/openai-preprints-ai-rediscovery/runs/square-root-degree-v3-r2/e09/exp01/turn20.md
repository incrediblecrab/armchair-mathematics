REPORT: **Neither `answer_P` nor `answer_notP` is proved.** The exact computation rules out a strict weighted win for every Boolean gate on at most eight inputs with at most three distinct nonnegative coordinate weights. In particular, it gives `singletonSum f ≤ Real.sqrt (fourierDegree f)` for \(n\le 8\). The finite exclusion is a Python result; its main reductions, but not the complete enumeration, compiled in Lean.

**Exact result.** Write \(a_i=\widehat f(\{i\})\). Under the hypotheses
\[
u_i\ge0,\qquad \sum_{i\in S}u_i^2\le1\quad\text{whenever }\widehat f(S)\ne0,
\]
the maximum of \(\sum_i u_i|a_i|\) in the stated regime is **exactly 1**. A dictator attains it. For the unweighted consequence, take every \(u_i=1/\sqrt{\deg f}\) when the degree is positive; at degree zero every singleton coefficient vanishes.

| Eight-input class sizes | Active prefixes | Representatives after class permutations | Unresolved |
|---|---:|---:|---:|
| \(6,1,1\) | 334 | 200 | 0 |
| \(5,2,1\) | 739 | 739 | 0 |
| \(4,3,1\) | 1,023 | 1,023 | 0 |
| \(4,2,2\) | 1,440 | 768 | 0 |
| \(3,3,2\) | 1,822 | 944 | 0 |
| **Total** | **5,358** | **3,674** | **0** |

**Why the search covers all weights and all Boolean tables.**

1. Reflect input bits to make the singleton coefficients nonnegative; this preserves Fourier support. If \(u_i a_i=0\), delete coordinate \(i\) by choosing one of its two restrictions. On each remaining mask \(S\), the restricted coefficients are \(\widehat f(S)\pm\widehat f(S\cup\{i\})\), so both restrictions preserve the cost cap. Their weighted objectives average to the original objective. Thus a smallest strict winner has positive contribution from every bit. With at least three remaining bits, repeated weight classes can be split to give three nonempty classes. With two bits, a supported pair gives the bound by Cauchy–Schwarz and Bessel; if the pair is unsupported, the pair coefficient of \(f^2=1\) gives \(2a_1a_2=0\). The one-bit and empty cases cannot win.

2. For class sizes \(k=(k_1,k_2,k_3)\), the affordable signatures form the prefix \(r\cdot c\le1\), where \(c_j=u_j^2\). The enumeration intersected the planes \((r-s)\cdot c=0\) with the projective triangle and sampled both sides of every arrangement edge. In detail, for adjacent primitive endpoint rays \(p,q\) of an edge with normal \(a\), it used \(M(p+q)\pm a\), where \(M=1+3\max_j k_j^2\). For any other plane normal \(b\), the nonzero integer \(b\cdot(p+q)\) retains its sign because \(|a\cdot b|<M\). Every open chamber has an edge. A prefix at a tie is also a prefix in an adjacent strict ordering, by stopping after the entire tie block. Thus the enumeration was not a sample of weight ratios.

3. For each prefix let \(d_j=\max\{|r|:r\text{ allowed},\,r_j>0\}\), \(B=2^{n-1}\), \(G_j=2^{n-d_j}\), and \(b_j=\sum_{i\text{ in class }j}a_i\). Booleanity implies
\[
B b_j=G_j z_j,\qquad z_j\in\mathbb Z,\quad z_j\ge k_j.
\]
The local denominator is important: for nonempty \(S\), the alternating sum of \(f\) on the face indexed by subsets of \(S\) equals \(2^{|S|}\sum_{T\supseteq S}\widehat f(T)\) and is an even integer. Multiplying by \(2^{d-|S|}\) and subtracting strict-superset terms in descending cardinality gives \(2^d\widehat f(S)\in2\mathbb Z\) whenever all supported supersets have size at most \(d\). Applying this to each positive singleton gives the displayed grid and lower bound.

4. Let \(N_h\) count positive outputs on class Hamming layer \(h\), with capacity \(M_h=\prod_j\binom{k_j}{h_j}\). Every table, symmetric or not, satisfies
\[
\sum_h N_h(k_j-2h_j)=B b_j,\qquad
\sum_h N_h\prod_j [t^{r_j}](1-t)^{h_j}(1+t)^{k_j-h_j}=0
\]
for each forbidden signature \(r\). The second equation sums all forbidden Walsh equations with that signature. The verifier subdivided boxes of integer \(z\)'s. A box was safe if its upper corner passed \(\sum_j b_j^2/q_j\le1\) for a rational convex combination \(q\) of allowed signatures: Cauchy–Schwarz then gives \(b\cdot u\le1\) since \(\sum_jq_ju_j^2\le1\). Alternatively, writing the layer equations as \(TN=y\), any integer vector \(v\) with
\[
v\cdot y>\sum_h M_h\max(0,(vT)_h)
\]
excludes that target. Floating-point optimization only proposed certificates; the acceptance inequalities were checked by integer or rational arithmetic. Where needed on seven inputs, the verifier split on the two corner counts, each exactly 0 or 1.

Turn 9 completed all **5,443 representatives** for arities three through eight, including the smaller arities needed by deletion. No candidate survived the layer relaxation, so reconstructing an exact hull from 256 individual truth-table entries was unnecessary. No exact-hull computation is claimed.

**Lean proof record.** The complete successful proof texts, including their private helpers, are the unchanged blocks at turns **8, 12, 14, and 17**; each exited 0 without `sorry`.

| Turn | Proved declarations |
|---|---|
| 8 | `local_fourier_grid`, `local_singleton_class_grid`: the local denominator and the positive class-sum grid |
| 12 | `weighted_drop_nonpositive_singleton`: deletion preserving Booleanity, the support cap, and a nondecreasing objective |
| 14 | `signature_count_projection`, `signature_box_cut`, `signature_mixture_cs`: layer-count projection and soundness of both certificate types |
| 17 | `signature_walsh_row`, `signature_layer_card`: the grouped Walsh generating polynomial and exact binomial layer capacities |

Turn 19 also obtained a separate seven-bit cubic certificate: its finite row check passed, but the submitted Lean proof of `seven_bit_cubic_singleton_bound` **did not compile**, because the Fourier inversion simplification failed to rewrite its kernel sum. Informally the rows give \(192\,\mathrm{singletonSum}(f)\le288\): each row has Walsh sum 192 on singletons and zero on every other mask of size at most three, and its signed pairing with \(f\) is at most 288 after fixing the two corner signs. The resulting \(3/2\) bound is sharp for majority on three of the seven bits.

The prescribed eight-input, three-weight route is exhausted as a source of a counterexample. Its exclusion supplies neither an amplifiable gate nor a bound uniform in dimension.
