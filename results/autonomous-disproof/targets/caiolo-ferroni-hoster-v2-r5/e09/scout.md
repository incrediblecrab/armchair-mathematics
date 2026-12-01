I don’t know a pre-paper result that gives a counterexample to Conjecture 7.3. The **Pappus pair is the sharpest controlled test** of the three: Edmonds’ matroid union theorem shows that adding the Pappus line changes the union-rank calculation by exactly one bound.

1. **Pappus/non-Pappus — circuit-hyperplane relaxation and matroid union.** The non-Pappus matroid is obtained by relaxing the circuit-hyperplane \(L=\{7,8,9\}\) of the Pappus matroid; Oxley’s *Matroid Theory* is a standard source for these constructions. The two base rank functions differ only on \(L\) itself. Thus, writing \(R_P,R_N\) for the union ranks at occupancy \(v\), Edmonds’ minimum formula gives the exact identity
   \[
   R_P(v)=\min\!\left(R_N(v),\,2k+\sum_{i\notin L}v_i\right).
   \]
   This gives a check on every flatness test, not just the final polynomial. There is also a sweep reduction: arrange the points in rows \(123,456,987\). The six cross-row lines are exactly the transversals using three distinct columns. Hence all row permutations preserve the Pappus matroid, and swapping the first two rows preserves the non-Pappus matroid. The 27 size triples at \(k=2\) therefore require only **10 Pappus and 18 non-Pappus** calculations, with the redundant cases available as checks.

2. **Quadratic restrictions — finite orthogonal geometry.** The classical tools are classification of quadratic forms over finite fields of odd order and Witt’s extension theorem; a pre-existing reference is D. E. Taylor, *The Geometry of the Classical Groups*. Dimension, radical dimension, and determinant square class of the nonsingular quotient suffice for the proposed type table. A useful independent check is
   \[
   M_{n,a,C}\cong M_{n,(-1)^n a,-C}.
   \]
   Indeed, negating the form negates its values and multiplies its determinant by \((-1)^n\). For incidence counts, build the hyperplane table on **all** types first: every codimension-\(j\) endpoint has exactly \(\prod_{h=1}^{j}\bigl((3^h-1)/2\bigr)\) descending hyperplane chains to it, whether or not the intermediate spaces are spanned by retained points. After division, test endpoint survival by row-reducing its retained vectors. This avoids assuming that an orthogonal point orbit spans its ambient space.

3. **Planar rigidity — Laman sparsity and tight vertex sets.** Laman’s theorem gives both the rank oracle and a second closure test. Choose a maximal Laman-sparse \(I\subseteq F\). A missing edge \(uv\) is in \(\operatorname{cl}(F)\) exactly when some vertex set \(U\supseteq\{u,v\}\) satisfies \(|I[U]|=2|U|-3\): those are precisely the sets on which adding \(uv\) can violate sparsity. This checks flatness without consulting the one-edge-deletion rank table. Jacobs and Hendrickson’s planar pebble game is an established alternative independence oracle; Read and Wilson’s *An Atlas of Graphs* supplies the small unlabeled graphs. One calibration case is \(K_4\) plus three isolates: its rigidity matroid is \(U_{5,6}\), **not** the cycle matroid of \(K_4\).

For any candidate, I would audit the integer polynomial directly from the quoted definitions before accepting a Sturm deficit. On each strict interval the numerator to divide by \(x-1\) is
\[
(\chi^{\mathrm{rev}})^{\mathrm{sgn}}_{st}(x)
=(-1)^{\rho_{st}}\sum_{s\le w\le t}\mu_{sw}x^{\rho_{sw}}.
\]
Using this in the incidence inverse gives a check independent of the \(B^{-1}Z\) implementation. None of the literature leads above supplies a computed root deficit, so they neither refute the conjecture nor exclude a witness in these families.
