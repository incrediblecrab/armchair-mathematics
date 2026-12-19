I don’t know a pre-paper counterexample to Conjecture 1.1. Three established constructions give exact tests for the proposed families. In particular, the decagon symmetry forces a parity constraint, and the \(A_8\) family has an explicit coefficient-one vertex; neither fact alone gives a log-concavity violation.

1. **Nonagon: use a snake graph to check the ear calculation.** Musiker–Schiffler–Williams, *Positivity for cluster algebras from surfaces* (2011), express each diagonal as a weighted perfect-matching sum divided by its crossing monomial. Setting boundary weights to \(1\) gives the coefficient-free expansion. Concretely, indexing the question’s triples from \(0\), Ptolemy gives
   \[
   p_{14}=
   \frac{a_0(1+a_0)(1+a_1)+a_2(1+a_0)u_1+a_1u_0u_1}
        {a_0a_1u_0u_1}.
   \]
   Rotation by three vertices gives the other two factors. The three numerator terms distinguish no ear, a single ear, and paired ears, respectively. This supplies a direct check on any candidate from \(g_e\): extract the three coefficients from the product of these rotated expressions **at one fixed central exponent**. Setting the \(a_i\) to \(1\) instead would sum different slices.

2. **Decagon: use the half-turn on ordered pairs of matching choices.** Write \(C_{b,c}(z)=[L^bR^c]F\), where \(z=p_{05}\) and \(L,R\) are the two triples exchanged by rotation, in corresponding order. The *entire* slice with off-\(05\) exponents \((d,d)\) is
   \[
   S_d(z)=\sum_{b,c}C_{b,c}(z)\,C_{d-c,d-b}(z).
   \]
   The index involution \((b,c)\mapsto(d-c,d-b)\) pairs all terms except those with \(b+c=d\). Consequently
   \[
   S_d(z)\equiv\sum_{b+c=d} C_{b,c}(z^2)\pmod 2.
   \]
   Thus **every odd-power coefficient on a symmetric slice is even**. This is a check on the full integer computation, not evidence that the odd coefficient is small. The first displayed sum, evaluated over \(\mathbb Z\), retains exactly the contributions needed for the three-coefficient test.

3. **Alternating \(A_8\): use interval representations rather than Laurent mutation of powers.** The relevant prior construction is the Caldero–Chapoton cluster character (*Cluster algebras as Hall algebras of quiver representations*, 2006). The denominator-vector recurrence after the two specified sweeps gives supports \([1,5],[1,7],[3,7],[3,8]\) for \(y_3,y_4,y_5,y_6\), respectively. On each interval the representation is thin, so its subrepresentations are precisely the subsets \(S\) closed under following arrows within the interval. With the question’s arrow convention, its cluster character is
   \[
   x^{b(I)}\sum_S x^{-B\mathbf1_S},\qquad
   b(I)_i=-\mathbf1_I(i)+\sum_{i\to j}\mathbf1_I(j).
   \]
   This gives a concrete starting vertex for the height test:
   \[
   v=\sum_I b(I)=(0,-2,2,-4,3,-3,1,-1),\qquad
   w=(0,1,-1,0,0,1,-1,0).
   \]
   Indeed \(Bw=\mathbf1\), so \(w\cdot(-B\mathbf1_S)=|S|\). Only the four empty subsets attain \(v\), giving coefficient \(1\). At this vertex the height-five computation is therefore exact using only tuples of subsets of **total cardinality at most five**, independently of \(m\).

These reductions provide certificate computations, but I have no explicit parameter and three Laurent coefficients violating the inequality. The conjecture is not refuted by the parity observations.
