**I don’t know a pre-paper result that settles any of the three parameter pairs, and I have no certified counterexample.** The most useful older techniques I know give exact checks on the proposed searches. In particular, the characteristic-two test has a stronger sieve than excluding \(s+1\), and the \(\mathbb F_7\) test can distinguish every false scalar survivor without multiplying polynomial matrices.

1. **\((22,5)\): classical continuants and cyclic symmetry.** Put \(T_i(x)=\begin{pmatrix}x&-e_i\\1&0\end{pmatrix}\). The continuant expansion gives
   \[
   \operatorname{tr}(T_1\cdots T_{13})
   =x^{13}+\sum_{j=1}^{6}(-1)^j M_j x^{13-2j},
   \]
   where \(M_j\) is the weight sum of the \(j\)-edge matchings of the cycle. This gives an independent polynomial check on any completion. It also gives a check on the **count**: the number of normalized completions must be divisible by 13. Rotation acts on weight words modulo common scaling. A fixed class would have a constant successive ratio \(r\) with \(r^{13}=1\) in \(\mathbb F_5^\times\), hence \(r=1\). But a constant nonzero word has \(M_1=13e_1\ne0\). Thus every solution orbit has size 13.

2. **\((26,8)\): Artin–Schreier theory and hyperelliptic divisor arithmetic.** The finite-field trace criterion is classical; a pre-paper source is Lidl and Niederreiter, *Finite Fields* (1983). For a linear factor \(s-a\) of \(b\), the criterion is exactly \(\operatorname{Tr}_{8/2}(a^{-1})=0\), since \(a^{-15}=a^{-1}\). Thus **only three of the seven nonzero linear roots are admissible**. More generally, each admissible irreducible factor gives two roots, each lifting uniquely through every power because the derivative is \(1\). CRT therefore predicts exactly \(2^{\omega(b)}\) candidates for \(d\) per admissible \(b\), where \(\omega\) counts distinct factors. A second way to generate the same candidates is the classical polynomial-pair representation of hyperelliptic divisors: set \(x=1/s\), \(u=x^7b(1/x)/b(0)\), and \(v=x^7d(1/x)\bmod u\). The condition becomes \(u\mid v^2+v+x^{15}\), on the genus-seven curve \(y^2+y=x^{15}\). Neither divisor existence nor the CRT count guarantees peeling.

3. **\((28,7)\): interpolation with a derivative.** There is a cheap exact test after the six scalar evaluations. Write \(P_i=\sum_{j=1}^{i}a_j\), with the matrices multiplied in the stated order. Differentiating one factor at a time at zero, where the other factors are upper triangular, gives
   \[
   R'(0)=\sum_{i=1}^{8} b_i(2P_i-P_8).
   \]
   For a scalar survivor, \(R=\lambda(s^7-s)\), so **the negative of this sum is the actual histogram bin \(\lambda\)**. An independent check is one evaluation at \(z^2=-1\) in \(\mathbb F_{49}\): \(z^7=-z\), hence \(R(z)=-2z\lambda\).

For an exclusion certificate independent of all three half-word reductions, the older graph-theoretic tool is **Hashimoto’s nonbacktracking matrix** \(B\) (1989). Index it by directed incidences from (1), with a transition when one incidence follows the other without reversal. Then \(\operatorname{tr}(B^{g_k})\) counts exactly the rooted, oriented BCs in the paper’s definition, including the no-reversal condition at the join. A zero trace would certify a counterexample directly. A zero from a reduced search needs one additional ingredient: a proof that **every** BC of the target length enters its normal form.
