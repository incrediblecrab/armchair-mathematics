**I have no counterexample.** The \(G_2(4)\) action can be ruled out using just three rows of class data, and the minimum on the proposed projective-point grid is exactly \(2/7\). For the \(\mathrm{Co}_1\) action I know an exact test, but not its result from memory.

**1. \(G_2(4)\) on \(G_2(4)/J_2\): order 15 rules it out.** The relevant ordinary character-table data are in Conway et al., *Atlas of Finite Groups* (1985). Each entry in the middle column represents one \(G_2(4)\)-class.

| Element order | Centralizer orders in \(G_2(4)\) | Number of \(J_2\)-classes |
|---|---|---:|
| 13 | \(13,13\) | 0 |
| 15 | \(15,15,15,15\) | 2 |
| 21 | \(21,21\) | 0 |

A class fixes a coset exactly when it meets \(J_2\). Two subgroup classes can meet at most two ambient classes, so **at least two order-15 classes are missed**, regardless of the fusion. Thus
\[
\delta\ \ge\ \frac2{13}+\frac2{21}+\frac2{15}
=\frac{174}{455}>\frac{89}{325}.
\]
This is a lower bound, not a claim about the full derangement list.

**2. \(\mathrm{PSL}_n(q)\) on points: the grid minimum is \(2/7\) at \((3,4)\).** The classical tools are the irreducible cubic torus and subspace-lattice Möbius inversion; Stong’s *Some asymptotic results on finite vector spaces* (1988) is a source for the related finite-linear-group cycle-index method. There is a shortcut that avoids the parameter sweep.

For \(n=3\), the norm-one torus gives \((N-\gcd(3,q-1))/(3N)\), where \(N=q^2+q+1\). For \(n\ge4\), let \(e_\lambda=\dim\ker(g-\lambda I)\) and form
\[
P_g(t)=\prod_{\lambda\in\mathbb F_q^\times}\prod_{i=0}^{e_\lambda-1}(1-q^it).
\]
Then \(P_g(1)\) is the derangement indicator. Truncating at degree three and evaluating at one gives a **lower** bound: if an eigenvalue exists, remove a factor \(1-t\); the truncated sum is then the nonpositive cubic coefficient of the remaining product. If no eigenvalue exists, the truncation is exact.

By subspace Möbius inversion, the expected coefficients through degree three are identical for \(\mathrm{SL}_n(q)\) and \(\mathrm{GL}_3(q)\): in each degree \(k\le3\) they count prescribed scalar actions on independent \(k\)-frames, and both groups are transitive on those frames. In dimension three the truncation is the whole polynomial, and missing every point means having irreducible characteristic polynomial. Hence for \(n\ge4,\ q\ge3\),
\[
\delta\ \ge\ \frac{q^3-q}{3(q^3-1)}\ \ge\ \frac4{13}>\frac27.
\]
Central scalars do not change fixed points. The cubic formula gives \(2/7\) at \(q=4\) and a strictly larger value elsewhere on the grid.

**3. \(\mathrm{Co}_1/\mathrm{Co}_3\): use the stored subgroup fusion.** Conway–Sloane’s *Sphere Packings, Lattices and Groups* (1988) is the classical source for the Leech-lattice construction. The ordinary-table route avoids constructing the module and, importantly, selects the specified orbit. With the GAP Character Table Library, the exact calculation to run is:

```gap
h := CharacterTable("Co3");;  g := CharacterTable("Co1");;
f := GetFusionMap(h, g);;
if f = fail then Error("no stored Co3-to-Co1 fusion"); fi;
miss := Difference([1..NrConjugacyClasses(g)], Set(f));;
c := SizesCentralizers(g);;
List(miss, i -> [ClassNames(g)[i], c[i]]);
Sum(miss, i -> 1/c[i]);
```

Neither order-23 class should be returned: its fixed-space dimension is \(24\bmod 11\), hence nonzero, and the fixed space of an odd-order isometry is nondegenerate for the polar form, so it contains a nonsingular vector. I have not evaluated the fusion sum and would not infer its sign relative to \(89/325\) from element orders alone.
