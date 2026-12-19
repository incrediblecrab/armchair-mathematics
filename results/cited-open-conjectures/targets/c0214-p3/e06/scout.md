**I don’t know a counterexample among skew shifted shapes.** Three classical techniques give exact checks tailored to these searches. There is also a useful negative control: a poset on which both proposed sign tests must succeed, but which is not a skew shifted shape.

1. **Two-column interface: count simultaneous violations.** Stanley’s labeled \(P\)-partition theory gives a direct interpretation of the interaction \(I\). Write \(F_S(t)\) for the polynomial with interface comparisons \(S\). By inclusion–exclusion,
   \[
   F_{\{8,9\}}-F_{\{8\}}-F_{\{9\}}+F_\varnothing
   \]
   counts, at positive integers \(t\), fillings that **violate both** comparisons. Reverse both interface edges and make them strict, leaving all internal edges weak. This is a labeled \(P\)-partition problem: use row-major labels within each block and give every lower-block cell a larger label than every upper-block cell. Its linear coefficient is exactly \(I\), so one descent enumeration checks the four-way subtraction independently. For a path-counting approach, the upper block translates seven columns left to the ordinary skew shape \((b+2,b+1,b)/(u)\); this is the block on which to try a Lindström–Gessel–Viennot determinant with interface values fixed.

2. **Block enlargement: check the whole certificate, not just its slope.** Stanley’s fundamental theorem of \(P\)-partitions gives the identity
   \[
   C_j=\sum_{k=0}^{j-1}A_k\binom{d-1-k}{j-1-k}.
   \]
   A surjective filling into \([j]\) cuts its row-major-labeled linear extension in \(j-1\) places. All \(k\) descents must be cut; the other cuts are free. Thus an independently computed proper-chain vector can check *every entry* of the descent computation. For a positive control on the enlargement itself, start with the full seven-row staircase: every proposed block transfer must give the same full fourteen-row staircase. By reflection across the diagonal, its polynomial is the classical symmetric-plane-partition product \(\prod_{1\le i\le j\le14}(t+i+j-2)/(i+j-1)\).

3. **Dyadic witnesses: use a triangular square root.** In the incidence algebra of the strict-partition interval, let \(Z_{uv}=\mathbf1_{u\le v}\). Then \((Z^t)_{uv}=\Omega_{v/u}(t)\), by multichain counting at positive integers and polynomial continuation. The unitriangular square root \(H\) of \(Z\) satisfies, for \(u<v\),
   \[
   H_{uv}=\frac{1-\sum_{u<w<v}H_{uw}H_{wv}}2.
   \]
   This gives an independent exact check on a candidate half-argument witness. For quarters and eighths, take another square root, replacing the numerator’s \(1\) by the previous matrix’s \(uv\)-entry. Only dyadic arithmetic is needed, and the recurrence includes every strict intermediate diagram, not just the 64 selected ones.

**Negative control, not a counterexample:** take one minimum covered by four incomparable elements. Conditioning on the minimum gives \(\Omega(t)=\sum_{i=1}^{t} i^4\), so \([t]\Omega=-1/30\) and \(\Omega(1/4)=-1/1024\). A skew shifted cell has at most two upper covers, so this poset cannot witness the conjecture. It does check both sign conventions without assuming that any proposed shape crosses zero.
