Once the small cases are exhausted, change the unit of search: **look for a family in which you can explain what would make the property fail.** An exact expression for three coefficients can be more useful than a table of a million polynomials.

1. **Track a signed defect, not just pass or fail.** *When:* every object in your census passes. Unless you have a theorem reducing large cases to small ones, the census says little about parameter combinations that first become possible at larger sizes. For an inequality $A\ge B$, record $A-B$. For coefficient positivity, fix the basis and whether zero is allowed. For log-concavity, record $D_i=a_i^2-a_{i-1}a_{i+1}$ and its index. For weak unimodality, look for a strict decrease followed by a later strict increase; a flat valley can defeat a test that checks only consecutive triples.

   For example, take a simplex on eight vertices and adjoin $r$ disjoint edges on new vertices. In its face polynomial, counting by cardinality, the first three nonconstant coefficients are $8+2r,\ 28+r,\ 56$. Every row through $r=20$ is unimodal. But the two margins for a valley are $r-20$ and $28-r$: at $r=21$ the coefficients are **50, 49, 56**. This family needs 50 vertices before it fails, yet finding the witness requires only two linear inequalities.

2. **Choose operations that can break the property.** *When:* you can generate many families but need to decide which deserve computation. Start with an equality case or a near miss. Give yourself independent controls over features such as width and length, or the sizes of two pieces joined at a bottleneck. Check that the construction preserves the conjecture’s hypotheses. Also check closure theorems: an operation that preserves the *conclusion* is a poor way to manufacture a first failure.

   For a poset, let $J(t)$ count order ideals by size. Disjoint union multiplies the two ideal polynomials, so it cannot destroy real-rootedness if both factors have it. Instead, put an $a$-element antichain entirely below a $b$-element antichain. An ideal either stays in the lower layer or contains that whole layer and a nonempty upper subset. Thus
   $$J(t)=(1+t)^a+t^a\big((1+t)^b-1\big).$$
   The coefficients at degrees $a-1,a,a+1$ are $a,1,b$. The unique ideal at the junction creates a valley for $a,b\ge2$. If symmetry is a required hypothesis, setting $a=b$ retains it without losing the valley.

3. **Compute the family, not its individual members.** *When:* objects grow by repeated attachment, or the same decomposition works at every size. Mark the size parameter with a second variable. Seek a recurrence, transfer matrix, or coefficient-extraction formula over the integers. If your defect uses only degrees $k-1,k,k+1$, there is usually no reason to expand the entire polynomial.

   Let $T_n(t)$ count tilings of a length-$n$ strip by monomers and dimers, marking dimers by $t$. Removing the last tile gives $T_n=T_{n-1}+tT_{n-2}$, with $T_0=T_1=1$. Hence
   $$\sum_{n\ge0}T_n(t)z^n=\frac1{1-z-tz^2},\qquad [t^k]T_n(t)=\binom{n-k}{k}.$$
   The coefficient formula also has a direct check: exactly $k$ of the $n-k$ tiles must be dimers. Python’s `math.comb(n-k, k)` now gives any feasible coefficient exactly; it is zero outside $0\le 2k\le n$. You can investigate indices growing with $n$, not just those in a precomputed table.

4. **Interpolate only after identifying the function space.** *When:* exact evaluations are cheap but a symbolic formula is elusive. A degree bound of $d$ makes $d+1$ distinct evaluations decisive. For a quasipolynomial, establish a period bound and interpolate each residue class separately. Without a bound, a fit is still useful for proposing a witness; recompute that witness without relying on the fit.

   Consider $f(m)=s_{(2,1)}(1^m)$, the number of semistandard tableaux of shape $(2,1)$ on an $m$-letter alphabet. A filling pattern using $j$ distinct letters has exactly $\binom mj$ lifts: choose the letters, then insert them in their prescribed order. Since $j\le3$, the degree is at most three. The values at $m=0,1,2,3$ are $0,0,2,8$. With `m` a SymPy symbol, `interpolate(list(enumerate([0, 0, 2, 8])), m).factor()` gives $m(m-1)(m+1)/3$. This illustrates why the basis matters: the function counts objects at every positive integer, yet its linear monomial coefficient is negative.

5. **Read the first term that survives cancellation.** *When:* ratios drift toward one, or signs look stable along a convenient slice. Expand the **defect**, not its two sides separately. A negative leading coefficient in a univariate polynomial defect guarantees eventual failure along that family; double the parameter until you obtain an exact negative value. With several parameters, inspect unbalanced regimes, residue classes, and slopes where the leading term vanishes. A positive leading term on one ray says nothing about those boundaries.

   Let $a_k$ count partitions of $k$ fitting in a $2\times n$ rectangle. For $k\le n$, choosing the smaller part gives $a_k=\lfloor k/2\rfloor+1$. Both products in the log-concavity test grow like $k^2/4$, so their leading terms tell you nothing. For odd $k=2j+1<n$, the exact defect is
   $$(j+1)^2-(j+1)(j+2)=-(j+1).$$
   At even indices $0<2j<n$ it is instead $j+1$. Sampling only even indices would give the wrong conclusion indefinitely, not merely up to some unlucky cutoff.

6. **Relax to statistics, then solve the realization problem.** *When:* the relevant coefficients depend on far fewer statistics than it takes to describe an object. Treat those statistics as integer variables, impose cheap necessary bounds, and solve for the region of failure. Search that region before searching objects. A point in it is a construction target, not a counterexample. If realization fails, try to extract the missing constraint rather than simply discarding the point.

   For $n$ labeled nonzero vectors spanning a plane, let $b$ count independent pairs. The independent-set polynomial is $1+nt+bt^2$, so failure of real-rootedness asks for $4b>n^2$, with $b\le\binom n2$. The relaxed point $(n,b)=(4,5)$ works numerically. To realize it, take three parallel classes of sizes $2,1,1$: pairs from different classes contribute $2+2+1=5$. Explicit vectors are $(1,0),(2,0),(0,1),(1,1)$. The same calculation rules out an entire search direction: with only two classes, $b=s(n-s)\le n^2/4$.

7. **Mine neighboring failures for constructions, not conclusions.** *When:* the literature on your exact assertion contains only positive evidence. Search for failed stronger properties, sharpness examples, and the same statistics under another name. Recover the object behind the published polynomial. Ask which feature caused the failure and which hypotheses it satisfies. A counterexample to a stronger property is only a lead for a weaker one: nonreal roots, for instance, do not imply nonunimodality.

   Reeve’s tetrahedra $R_m=\operatorname{conv}(0,e_1,e_2,(1,1,m))$ are a standard source of negative Ehrhart coefficients. Their lattice-point counting series is
   $$\sum_{s\ge0}|sR_m\cap\mathbb Z^3|t^s=\frac{1+(m-1)t^2}{(1-t)^4}.$$
   Extracting the coefficient of $t^s$ gives $\binom{s+3}{3}+(m-1)\binom{s+1}{3}$, whose linear coefficient in $s$ is $(12-m)/6$. Now test a neighboring property directly: the numerator has coefficients $1,0,m-1$, already nonunimodal at $m=2$. The construction transfers, not the implication. If the new conjecture requires an interior lattice point, these tetrahedra are inadmissible.

8. **Certify the object, the invariant, and the failure separately.** *When:* a search or numerical root plot produces a candidate. Save an explicit constructor or object, verify every hypothesis, and recompute the needed coefficients from the definition if feasible. Report the failing index and exact integers or rationals. For real-rootedness, use exact root isolation or a Sturm count; increasing floating-point precision is not a certificate.

   For the four-vertex star, an independent set either omits the center and uses arbitrary leaves, or consists of the center alone. Thus $P(t)=(1+t)^3+t$. Its derivative $3(1+t)^2+1$ is strictly positive, so this cubic has exactly one real root, which is simple. That is a complete hand certificate. For a less transparent polynomial over the rationals, the corresponding exact Python check is:

   ```python
   from sympy import Poly, oo, symbols

   t = symbols("t")
   p = Poly((1 + t)**3 + t, t, domain="QQ")
   q = p.sqf_part()
   assert q.count_roots(-oo, oo) == 1 and q.degree() == 3
   ```

   Comparing the real-root count with the degree of the **square-free part** matters: a repeated real root must not be mistaken for a missing real root.
