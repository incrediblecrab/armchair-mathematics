**None of the ten proposed actions is a counterexample.** Classical cycle counting, the octonion construction, and rational maximal-torus counting give exact lower bounds strictly above \(89/325\) in every case. These are lower bounds on the derangement proportions, not claims about their exact values or a proof of the universal statement.

**\(A_{a^2}\): a long-cycle sieve suffices.** In the classical wreath-product cycle construction, every cycle of a permutation preserving a block partition has length \(dt\), where \(d\leq a\) is the length of a block cycle and \(t\leq a\) is a cycle length of its return permutation. Thus a single length not expressible as such a product certifies a derangement. For \(n/2<\ell\leq n-2\), the proportion of \(A_n\) containing an \(\ell\)-cycle is exactly \(1/\ell\): the cycle is unique, and the remaining permutations split equally by sign. These events are disjoint for different \(\ell\).

| \(a\) | Range of \(\ell\) | Products \(dt\) in that range | Lower bound on \(\delta\) |
|---|---|---|---:|
| 5 | 13–23 | 15, 16, 20 | \(8/23\) |
| 6 | 19–34 | 20, 24, 25, 30 | \(12/34\) |
| 7 | 25–47 | 25, 28, 30, 35, 36, 42 | \(17/47\) |

**\(E_7(2)/P_7\): four primes suffice.** None of \(127,43,19,11\) divides \(|P_7|\), by the order formula for its \(E_6(2)\) Levi. Every element whose order is divisible by one of these primes is therefore a derangement. The classical tools here are Carter’s Weyl-group classes and the Steinberg count of rational maximal tori. For an order condition depending only on the semisimple part, one averages the proportion in \(T_w\) with weight \(1/|C_W(w)|\). This counts **all** elements, not just regular semisimple ones: in each connected semisimple centralizer, the number of rational maximal tori equals the number of unipotent elements.

Here is a short certificate for the Weyl weights. Use \(W(E_7)=\{\pm I\}\times\operatorname{Sp}_6(2)\). An order-7 element acting on dual irreducible 3-spaces has centralizer of order 7 in \(\operatorname{Sp}_6(2)\); its two lifts give characteristic factors \(\Phi_7,\Phi_{14}\), each with class weight \(1/14\). An irreducible order-9 element has centralizer of order 9 (the norm-one torus of \(\mathbb F_{64}/\mathbb F_8\)); its negative lift gives \(\Phi_{18}\) with weight \(1/18\).

For the fourth prime, an order-5 subgroup on a nondegenerate 4-space has centralizer \(C_5\times\operatorname{Sp}_2(2)\) and normalizer of order at most \(120\). Each conjugate subgroup accounts for \(4\cdot6\) distinct elements having that subgroup as their 5-part, so at least \(1/5\) of \(\operatorname{Sp}_6(2)\) has order divisible by 5. In each pair of lifts exactly one has factor \(\Phi_{10}\): in rational dimension 7 the only possible factors involving 5 are \(\Phi_5,\Phi_{10}\), and they cannot both occur. This gives weight at least \(1/10\).

The four Weyl conditions are disjoint by dimension. Evaluating the factors at 2 gives torus orders divisible by \(127,43,19,11\), respectively. In an abelian torus of order divisible by \(r\), at least \(1-1/r\) of its elements have order divisible by \(r\). Hence
\[
\delta\ \geq\ \frac9{127}+\frac3{43}+\frac1{19}+\frac1{11}
\ >\ \frac{89}{325}.
\]
This sieve avoids the possible error of treating different torus occurrences of a nonregular semisimple element as different classes.

**\(G_2(q)\): count elements fixing only lines of the opposite type.** Choose a line \(L\) of the *opposite* type from the action being tested. Write its stabilizer as \(H=K:2\), with \(K=\mathrm{SL}_3(q)\) or \(\mathrm{SU}_3(q)\). In the octonion construction, \(L^\perp\) is the natural module plus its dual in the split case, or the natural unitary module under restriction of scalars. If \(k\in K\) has neither eigenvalue \(1\) nor \(-1\) on the natural module, \(L\) is its unique invariant nonsingular line. Consequently **half its frequency in \(K\)** contributes to the ambient derangement proportion: summing over conjugates of \(L\) counts each such element exactly once.

For a uniform \(k\), the expected number of natural-module eigenlines with scalar \(1\) or \(-1\) is \(2/(q-1)\) in the split case and \(2q/(q^2-1)\) in the unitary case. Indeed, the nonzero vectors form one \(K\)-orbit in the split case and \(q\) orbits indexed by norm in the unitary case; divide the expected eigenvector count by the number of nonzero vectors per line. Thus both actions have \(\delta\geq \tfrac12(1-2/(q-1))\). At \(q=7\) this is **\(1/3\)**. At \(q=5\), add the disjoint regular unipotents: they have order 25, impossible in either stabilizer. Their proportion is \(1/q^2\), by counting in their unique Borel with both simple-root coordinates nonzero. This gives **\(1/4+1/25=29/100\)**.

At \(q=3\) three disjoint orders give a certificate for both actions:

1. The irreducible torus in \(K\) has prime order \(m=13\) or \(7\) and normalizer order \(3m\). Its nonidentity elements fix only \(L\), contributing \((m-1)/(6m)\geq1/7\).
2. The regular unipotents have order 9, impossible in either stabilizer, and contribute \(1/9\).
3. Take the graph involution \(t\in H\setminus K\) with \(C_K(t)=\mathrm{SO}_3(3)\cong S_4\), and take \(u\) of order 3 in that centralizer. On \(L^\perp\) the two \(t\)-eigenspaces are natural orthogonal 3-spaces: \(t\) interchanges the dual summands in the split model and acts by conjugation in the unitary model. On each, \(u\) fixes just an isotropic line. Since \(t\) negates \(L\), the \(+1\)-eigenspace of \(tu\) is isotropic and its \(-1\)-eigenspace is \(L\) plus an isotropic radical line. Thus \(tu\) fixes exactly **three** nonsingular lines, all of the type of \(L\). Also \(|C_H(tu)|=6\), since \(t,u\) are powers of \(tu\) and an order-3 element has centralizer 3 in \(S_4\). The \(H\)-class alone therefore contributes at least \(1/(6\cdot3)=1/18\) after dividing the line incidences by three.

The resulting \(q=3\) lower bound is **\(1/7+1/9+1/18=13/42\)**. In particular the outer coset helps certify derangements on the opposite orbit; ignoring its negated lines would miss the order-6 contribution.
