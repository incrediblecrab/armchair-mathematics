REPORT:

Neither `answer_P` nor `answer_notP` was proved. The main Lean result is **`RegularQuartet.dimension_of_regular_quartet`**: if \(s(f)\le4\), \(f\) has \(\mathbb F_2\)-degree at most four, and a quartic monomial uses four coordinates of derivative density \(1/8\), then \(f\) has **at most eight active coordinates**. The full Lean declaration and proof are in turn 19, which compiled with exit code 0.

A consequence is that **no function of degree at most four and sensitivity at most four admits a fractional packing of weight \(q>16\)**. This conclusion follows by the argument below; the component lemmas compiled, but the entire consequence was not compiled as one Lean theorem.

**Regular quartet.** Write \(y\) for the four monomial coordinates and \(z\) for the others. The fourth derivative is the parity of the \(y\)-fiber and equals one for every \(z\). In each internal direction, the crossing-edge count has this same parity: pairing the 16 vertices along that direction counts each vertex once. Thus every fiber has at least one crossing edge per direction. Density \(1/8\) gives exactly one *on average* per fiber, since each crossing edge has two endpoints. Hence every fiber has exactly one in each direction.

The checked four-cube lemma then gives
\[
f(y,z)=h(z)\mathbin{\mathrm{XOR}}[y=g(z)].
\]
The parity on the face \(y_j=0\) is one exactly when \(g_j(z)=0\): the constant background contributes an even number of ones. This face parity is a third derivative evaluated with the internal bits fixed, so its derivative in any exterior direction is constant by the degree-four hypothesis. Consequently, an exterior direction either preserves \(g\) everywhere or moves it everywhere.

At \(y=g(z)\), the four internal crossings exhaust sensitivity. If an exterior direction preserves \(g\), it must therefore preserve \(h\) and is inactive. If it moves \(g\), it must toggle \(h\), so it crosses at exactly 14 of the 16 addresses: all except the old and new marked addresses. Writing \(n\) for the number of active coordinates, the average sensitivity is therefore
\[
\frac48+(n-4)\frac78\le4,
\]
giving \(n\le8\). The compiled proof uses an equivalent pointwise contradiction: for five active exterior directions, choose one of the 16 addresses different from the current mark and all five new marks. It has at least five crossings.

**Fractional packing.** Discard inactive coordinates; projecting blocks and adding the weights of equal projections preserves the packing weight and does not increase any retained load. Let \(E\) be the exceptional coordinates, those whose derivative density is not \(1/8\), and put \(e=|E|\). For \(n\ge3\), `RMWeight.minimum_or_gap` gives the cubic derivative weight gap: a nonzero derivative either has density \(1/8\) and affine-flat support, or has density at least \(3/16\). Its translation-degree hypothesis applies because subtracting a translate of a multilinear polynomial cancels its top-degree terms. Summing densities gives
\[
\frac{n-e}{8}+\frac{3e}{16}\le4,\qquad 2n+e\le64.
\]

For \(n>8\), every quartic monomial must meet \(E\), by the quartet theorem. Fix \(E\) to its values at the packing base \(x\). The resulting slice is cubic and still has sensitivity at most four. Each active slice coordinate has a nonzero derivative of degree at most two, hence density at least \(1/4\). Since these densities sum to at most four, the slice depends on a set \(A\) of at most 16 coordinates. In particular, **\(n=32\) is impossible**: it would force \(E=\varnothing\), making the entire function such a slice.

Let \(S\) be the singleton-sensitive coordinates at \(x\). Every sensitive block \(B\) satisfies
\[
2\le 2|B\cap E|+|B\cap A|+|B\cap S|.
\]
Indeed, if \(B\) misses \(E\), then \(B\cap A\) alone changes the slice value. This intersection is nonempty, and if it is a singleton, its coordinate belongs to \(S\). Multiplying by the nonnegative block weights and summing, each coordinate contributes load at most one. Thus \(2q\le2e+16+4\). The same charge with all coordinates available and none frozen gives \(2q\le n+4\).

For \(n\le28\), the ambient bound gives \(q\le16\). For \(n=29,30,31\), the exceptional counts are at most \(6,4,2\), respectively, giving **\(q\le16,14,12\)**. These bounds apply to every actual completion; no feasibility relaxation or enumeration of completions is needed.

**Verification boundary.** The exact Lean texts for the weight gap, slice influence bound, freezing lemmas, and packing charge are in successful turns 8 (`RMWeight.minimum_or_gap`), 11 (`SliceInfluence.active_bound`), 15 (`FixedSlice.cubic_on_slice`, `freeze_sensitivity`, `controls`), and 4 (`QuarticSlicePack.slice_price`, `excludes_weight_gt_sixteen`). Turn 14 did not compile as a whole: three repeated-direction cases simplified to `false = true` without closing the contradiction. Turn 15 certified those cases separately. The transport, arbitrary-coordinate reindexing, and final packing bound were not checked together, and no axiom audit was performed. This line rules out a degree-four \(q>16\) seed at sensitivity four; it gives no bound for unrestricted degree and sensitivity.
