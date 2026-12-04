REPORT:

Neither `answer_P` nor `answer_notP` was proved. No strict weighted witness was found. The search did establish that an **arity-minimal witness on seven inputs would have to lie in a chamber of maximum allowed mask size five**. Of the 12,903 such chambers, at least 9,417 were excluded. These are finite mathematical and computational results, not Lean theorems.

**Exact chamber coverage.** For sorted squared weights \(c_0\le\cdots\le c_6\), put \(d_i=c_i-c_{i-1}\), with \(c_{-1}=0\). The cost of \(S\) is the dot product of \(d\) with the seven suffix counts of \(S\). Thus every chamber is a downset in suffix-count order. For each candidate downset, every minimal excluded mask must cost strictly more than every maximal included mask. The enumeration checked either an integer \(d\ge0\) satisfying all these comparisons or a nonzero nonnegative integer combination of comparison rows whose coordinates are all nonpositive. This classified all 44,314 nonempty downsets: **29,374 realizable, 14,940 infeasible**. The ordered realizable-mask digest was `cec9f60d8a13e649e1b03eb7e472f352e2df461fa4360dea06918c7af4421f1f`.

Of the realizable chambers, 28,262 allow all seven singletons:

| Maximum allowed mask size | Chambers | Excluded for an arity-minimal seven-input witness |
|---|---:|---:|
| 1–3 | 1,883 | 1,883 |
| 4 | 12,364 | 12,364 |
| 5 | 12,903 | at least 9,417 |
| 6 | 1,111 | 1,111 |
| 7 | 1 | 1 |

Minimality matters: if a singleton coefficient vanishes, fixing that input preserves the original objective on average, so one restriction does at least as well. Every supported mask of the restriction comes from a supported mask upstairs by deleting at most the fixed input, so its cost cannot increase. Hence in a minimal witness all seven singleton coefficients can be taken strictly positive after input reflections. For the size-seven row, the full mask fits, and Cauchy–Schwarz gives the bound immediately.

**Quartic exclusion.** Write \(w_i=8\widehat f(\{i\})\). These are integers: expand \((1-f)/2\) in the \(0/1\) monomial basis, where finite differences give integer coefficients. Only allowed masks can occur, by downward closure. Modulo two, the vector \(w\) is in the span of the incidence vectors of allowed quartets, since all smaller monomials contribute even integers.

For degree at most four, the odd part \(p(t)\) of the symmetrized function, at sign sum \(t\), is an odd cubic bounded by one on the layers. Its singleton sum is \(\mathbb E[t p(t)]\). On six inputs this is \(3p(4)/2\); on seven it is \(7(p(3)+p(5))/8\), as is checked on \(p(t)=t,t^3\). Consequently every six-coordinate subtotal of \(w\) is at most 12, by restricting the seventh input and averaging, and the total is at most 14. This leaves 1,717 positive integer candidates before chamber constraints.

There is an explicit supported-mask certificate for the extremal total 14. The six-coordinate bounds force \(w=(2,\ldots,2)\). Equality forces \(p(3)=p(5)=1\), hence \(p(7)=0\) by cubic interpolation. Thus \(f=+1\) on negative-bit layers 1 and 2, \(f=-1\) on layers 5 and 6, and the two endpoints agree. Applying \(-f(-x)\) if needed makes both endpoints \(+1\) without changing the singleton vector or support. The Newton expansion of \((1-f)/2\) now has only triple coefficients \(a_T\) and quartet coefficients \(b_Q\). Evaluation at the full set and its seven one-point deletions gives
\[
\sum a_T=7,\qquad \sum b_Q=-7,\qquad a_i+b_i=-1,
\]
where the subscript \(i\) denotes summation over sets containing \(i\). The singleton equation is \(2a_i+b_i=2\), so \(b_i=-4\) for every \(i\).

In units of \(1/8\), the Fourier mean is 1, the singleton squared mass is 28, and the integer triple coefficients sum to \(2(7)+4(-7)=-14\). Their squared mass is therefore at least 14. Parseval leaves \(\sum b_Q^2\le64-1-28-14=21\). Put \(P_+=\sum_Q(b_Q)_+\); then \(7+2P_+=\sum|b_Q|\le21\), so \(P_+\le7\). Mix quartets with probabilities \((-b_Q)_+/(7+P_+)\). Each is supported because \(\widehat f(Q)=-b_Q/8\). The inclusion marginals are \(q_i=(4+p_i)/(7+P_+)\), with \(0\le p_i\le P_+\) and \(\sum p_i=4P_+\). The chord bound for \(1/(4+x)\) gives
\[
\sum_i\frac{\widehat f(\{i\})^2}{q_i}
\le \frac{7+P_+}{16}\left(\frac34+\frac4{4+P_+}\right)
\le \frac{343}{352}<1.
\]
Cauchy–Schwarz excludes a strict hit. This also handles degree at most three: positive singleton coefficients there are multiples of \(1/4\), forcing total \(w\ge14\), hence equality.

For the other quartic candidates, exact four-input restriction inequalities and rational mask mixtures left **697 chamber/vector instances, involving 18 distinct vectors**, all of total 12. The Boolean oracle imposed zero parity-signed sums on every face in each inclusion-minimal forbidden direction; these constraints kill exactly the forbidden Fourier columns and their supersets. The six-input identity above encoded each prescribed subtotal: \(12-\sum_{j\ne i}w_j\) is the number of sign errors on the \(t=\pm4\) layers across the two restrictions of input \(i\). Glucose returned UNSAT in 29 larger-ideal cases; containment covered the other 668. The oracle transcript digest was `3d1acbb07e6edce5524e1818fa842f81cd6799f6cff186e80db49e6d67694650`. The UNSAT results were not replayed in Lean.

**Size-six exclusion.** The lightest six inputs fit together. Writing \(f(z,x_6)=g(z)+x_6 h(z)\), Booleanity says exactly one of \(g,h\) is nonzero at each \(z\), with value \(\pm1\). At fixed \(h\), the optimal lower-six objective is therefore \(2^{-6}\sum_{h(z)=0}|r\cdot z|\). The calculation split by \(M=\sum h\ge0\) and used 18 integer rays spanning 21 lower-weight cones. Bounds on pairs of generating rays certify a whole cone: expanding in nonnegative ray coefficients preserves an entrywise quadratic comparison against the cost of a mask mixture.

Local ternary-table bounds covered 752 chambers; integer interpolation of discrete derivatives covered another 316. In the remaining 43, only \(M=20,32,36,40\) remained. For an even score \(y\) made of a constant and forbidden Walsh columns, the pointwise inequality
\[
1_{h(z)=0}|r\cdot z|+h(z)y(z)\le\max(|r\cdot z|,|y(z)|)
\]
bounds the ray objective after summing and subtracting \(M\widehat y(\varnothing)\). Integer-scaled dual scores closed all four remaining mean classes, with no moment branching needed. The 329 exact ray-dual digest was `61bf06316c0e252dab6c9feb751ec487439bb7ddca3393f2b51c06cde4c04951`.

**Quintic obstruction.** When the two heaviest inputs can occur together, the sorted-prefix lattice and Walsh-dual pass excluded **5,207 of 8,667** chambers. When that pair is forbidden, write \(f=g+x_5u+x_6v\) on the five light inputs. The three ternary channels have disjoint domains partitioning the light cube. Splitting by the two positive heavy means, checking joint Walsh duals, and enumerating the heavier channel’s domain for small links excluded **4,210 of 4,236** chambers. These two counts are disjoint, giving the 9,417 lower bound above.

The latter test still had **92 mean pairs in 26 chambers**. For example, light-mask link bitsets `0x1fffffff` and `0xf` remained at mean numerators \((4,24)\) and \((8,16)\), denominator 32. These are **not truth tables**: the bounds need not be attained by a single legal lighter channel on the complement of the heavier domain. The final refinement digest was `3b507afc99079c20559b06ef2e31b506c16e403ae0c3a0dc2c40e103d9874b76`. An exact conditional Boolean oracle is a concrete next test for those 26 chambers. Even complete exclusion on seven inputs would not by itself prove `answer_P`.
