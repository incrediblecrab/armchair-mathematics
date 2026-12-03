REPORT:

**The proposed quartic amplifier is not Boolean-realizable at any arity.** More generally, the exact finite screen excluded every Boolean gate of degree at most four whose bias polynomial \(Q\) has an interior fixed point \(r\) with \(|Q'(r)|>2\). This rules out the specified construction, not \(P\) or its negation. Neither `answer_P` nor `answer_notP` was proved in Lean.

**Direct 13-bit obstruction.** Write \(g\) for the \(0/1\)-valued gate and \(c_j\) for the sum of its degree-\(j\) multilinear coefficients. Its number of accepted weight-\(k\) inputs is
\[
A_k=\sum_{j\le k}\binom{n-j}{k-j}c_j,
\]
because each degree-\(j\) monomial contributes on exactly that many inputs. For the proposed profile, \(A_1=7\) and \(A_3=285=\binom{13}{3}-1\). Restrict to any six accepted singleton coordinates, setting all other bits to zero, and let \(B_j\) be the restricted layer counts. Then \(B_0=0,\ B_1=6,\ B_2\le15,\ B_3\ge19,\ B_4\le15\). By Möbius inversion and degree at most four, the value at the all-ones restricted input is
\[
\sum_{j=0}^4 B_j\sum_{t=0}^{4-j}(-1)^t\binom{6-j}{t}
=5B_0-4B_1+3B_2-2B_3+B_4
\le -24+45-38+15=-2.
\]
That contradicts Booleanity without any truth-table search. Separately, on eight bits, **0 of 2,410** exact-quartic profiles passing the layer-count bounds had the required fixed point.

**Why the all-arity screen is finite.** Put \(f=1-2g\), \(b_S=8\widehat f(S)\), and \(h_j=\sum_{|S|=j}b_S\). Substituting \(x_i=(1-\chi_i)/2\) into the integer multilinear expansion of \(g\) shows that each \(b_S\) is integral and
\[
h_j=8\mathbf1_{j=0}-(-1)^j\sum_{i=j}^4\binom ij2^{4-i}c_i.
\]
Parseval gives \(\sum_S b_S^2=64\), so \(\sum_{|S|=j}b_S^2\ge |h_j|\). Each relevant coordinate has influence at least \(1/8\): its nonzero discrete derivative has degree at most three, and fixing the variables outside a maximum-degree monomial leaves that monomial’s coefficient nonzero. Thus at least one assignment on its at most three variables makes the derivative nonzero. Summing influences by Parseval bounds the number \(m\) of relevant coordinates:
\[
8m\le\sum_S |S|b_S^2
\le4(64-h_0^2)-\sum_{j=1}^3(4-j)|h_j|.
\]
In particular \(m\le32\). For the proposed profile \(h=(-1,-16,2,24,-1)\), giving **\(m\le22\)**.

**Exhaustion and certificates.** A quartic is determined by \(a=Q(0), b=Q(1), s=Q'(0), t=Q'(1)\), and \(v=16Q(1/2)\). The endpoints are bits; \(s=(1-2a)k\) and \(t=(2b-1)l\), where \(k,l\le32\) count sensitive coordinates at the respective endpoints; and \(v\) is an integer from 0 to 16. Enumerating these parameters, applying the Parseval and arity bounds, and checking all layer counts at the resulting padded arity left **3,526 nonlinear profiles**. Exact rational root isolation for \(Q-p,Q'-2,Q'+2\) left **32** with the required interior fixed point.

For each of those 32, partition the padded coordinates into \(k\) sensitive and \(m-k\) insensitive coordinates at zero. Let \(z_{uv}\) be the mean multilinear coefficient over monomials using \(u,v\) coordinates from the two parts. On a uniformly selected input with exactly \(i,j\) ones in those parts, the mean gate value is
\[
a+(1-2a)i+
\sum_{2\le u+v\le4}\binom iu\binom jv z_{uv}\in[0,1].
\]
Also \(\sum_{u+v=d}\binom ku\binom{m-k}v z_{uv}=c_d\) for \(d=2,3,4\). Every such coefficient satisfies \(|z_{uv}|\le2^{u+v-1}\), since each individual Möbius coefficient is a difference of two sums of that many bits.

**All 32 systems had integer-checked infeasibility certificates**, using either the original profile or its input reversal \(Q(1-p)\). Specifically, write the constraints as \(Mz\le B,\ Hz=c\). For integer weights \(y\ge0,w\), feasibility requires
\[
y^\top B+w^\top c+
\sum_{u,v}2^{u+v-1}\big|(M^\top y+H^\top w)_{uv}\big|\ge0.
\]
The LP solver only suggested weights; the negative sign was checked by integer arithmetic in every case. For the proposed profile at padded arity 22, the weights recorded in turn 4 give **\(-498410547\)**. Padding by irrelevant coordinates preserves \(Q\), so this excludes smaller arities as well.

The Lean attempt to certify that last box obstruction stopped at a parser error in the multiline `norm_num ... at` invocation; no Lean lemma compiled. The single-gate quartic interior-fixed-point line is therefore exhausted computationally, while the formal question remains unresolved.
