I know of **no pre-paper counterexample** to the stable principal specialization. The reported evidence through order 20 favors the conjecture in that range. From memory, these are the most relevant leads for testing the three hypotheses:

1. **Order 21: Otter’s tree enumeration and Heil–Ji’s rooted recurrence.** If \(r_j\) counts rooted trees of order \(j\), Otter’s multiset product gives the coverage target \([z^{20}]\prod_{j=1}^{10}(1-z^j)^{-r_j}=2{,}144{,}505\). No symmetry correction at the centroid is needed: deleting it leaves branches of order at most 10, and conversely that bound makes the new vertex the unique centroid. Heil and Ji’s rooted symmetric-function sequence, developed for the **full** chromatic symmetric function, adapts directly. Write \(S_T=\operatorname{ps}(X_T)\) and let \(F_T(q^c)\) be the contribution with root color \(c\), zero-based. For branches \(B\),
   \[
   F_T(u)=u\prod_B\bigl(S_B-F_B(u)\bigr),\qquad
   S_T=\sum_{j=1}^{|T|}\frac{[u^j]F_T(u)}{1-q^j}.
   \]
   The second formula sums over **all** root colors without truncating the palette. Cache \(F_B\) by rooted type, but compare the resulting \(S_T\) globally across branch inventories.

2. **Six leaves: restricted \(U\)-polynomials.** Stanley’s spanning-subgraph expansion and Noble–Welsh’s \(U\)-polynomial encode the same component partitions on trees, up to sign. Aliste-Prieto, de Mier and Zamora constructed nonisomorphic trees agreeing on restricted \(U\)-polynomials and related these constructions to Prouhet–Tarry–Escott equal-power-sum data. There is a useful limit to that analogy: in your proposed trade, the signed difference for \((n-7,3,2,2)\) is **exactly \(c\)**. This partition requires three cuts; the other two terms of \(p_{n-7}K\) require five. Thus a pair agreeing through three cuts **cannot** realize the proposed nonzero trade. Conversely, that single three-cut count determines the candidate \(c\) before checking the rest of \(V_T-V_{T'}\).

3. **Minimum-weight trades: chromatic sum and chromatic strength.** Kubicka and Schwenk’s chromatic sum is your minimum weight plus \(|V(T)|\). Jiang and West’s work on minimum-sum colorings of trees gives branch constructions forcing many colors in an optimum, making them natural gadget families beyond cherries. For an unrestricted minimum weight \(w\), the exact number of minimizers using **three**, rather than *at most* three, colors is
   \[
   [q^w]\bigl(\operatorname{ps}_3(X_T)-\operatorname{ps}_2(X_T)\bigr).
   \]
   This works because a minimizer cannot skip a smaller color: shifting higher colors down preserves properness and reduces weight. Both palette counts must be taken at the same unrestricted \(w\).

For an exact certificate on a modular survivor, Stanley’s expansion gives a direct independent computation: sum \((-1)^{|A|}D_n/\prod_C(1-q^{|C|})\) over \(A\subseteq E(T)\), where \(C\) runs over components of \((V,A)\). Each quotient is an integer polynomial: for every \(d\), at most \(\lfloor n/d\rfloor\) component sizes are divisible by \(d\). Equal numerators for two distinct canonical tree codes would settle the question negatively; none of the literature constructions above supplies such a pair.
