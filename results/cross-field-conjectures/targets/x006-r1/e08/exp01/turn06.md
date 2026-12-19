REPORT:

**The hypothesis holds.** For three agents, every ordered instance with row \(i\) magnitudes in \(\{0,1,h_i\}\), for arbitrary independent \(h_i>1\), admits exact TPROP1 at every prefix. The certificate covers all 125 signed column types directly, including items that are goods for some agents and chores for others. In fact, for each fixed sequence of signs and low/high tags, **one recipient map works simultaneously for every choice of the three ratios**.

**Why two integer tests cover every real ratio.** Encode an entry by \(x\in\{-2,-1,0,1,2\}\), with magnitude 2 denoting the high tag. Define the two unit-valued projections
\[
v^0(x)=\operatorname{sgn}(x),\qquad
v^1(x)=\operatorname{sgn}(x)\mathbf1_{\{|x|=2\}}.
\]
The actual utility in row \(i\) is \(v^0+(h_i-1)v^1\). At each prefix let \(D^k=v^k(G_t)-3v^k(A_i(t))\), let \(R^k\) be the largest eligible repair in projection \(k\), and put \(Q^k=D^k-3R^k\). An eligible high item maximizes both projected repairs; if none exists, \(R^1=0\). Thus the **single-item** repair in the actual row gives exactly
\[
D-3R=Q^0+(h_i-1)Q^1.
\]
Keeping both \(Q^0,Q^1\le0\) therefore suffices on the entire ratio domain, without breakpoint sampling.

**Exact closure certificate.** A state records \((D^k,Q^k)\) for both projections of all three agents. Smaller is better in every coordinate. For a fixed next recipient, let \(\delta\) be the change in a projected deficit and \(e\in\{0,1\}\) the repair offered by the new item. Then
\[
D'=D+\delta,\qquad Q'=\min(Q,D-3e)+\delta.
\]
Both updates preserve componentwise dominance. A frontier \(S\) covers \(T\) if every state in \(T\) has a componentwise no-larger witness in \(S\).

Replaying the 201 reference words from \(h_i=3/2\) and adding nine words closed all \(210\cdot53=11{,}130\) common-sign transitions uniformly. An independent computation built reference frontiers directly from disjoint ownership masks, rejecting a mask at its first prefix with \(Q^k>0\). It produced **165 nonempty labeled references**, with depth counts **\(1,28,70,60,6\)**. For **all \(165\cdot125=20{,}625\) labeled transitions**, fair one-step successors covered a reference. The check verified **43,898 target-state witnesses**. Starting from the empty reference, dominance therefore guarantees a nonempty frontier of prefix-fair histories after every finite word.

To reproduce the reference set, enumerate the 27 nonnegative tag triples lexicographically, followed by their negatives in the same order, omitting the duplicate zero. Start with the empty word as the only generator and reference. Process generators in insertion order, trying those 53 columns in order. Whenever an extension’s frontier covers no current reference, append the extension as a generator and add all its agent permutations as labeled references. This gives 47 generators and the 165 references above. For the final check, sort references by `(length, word of zero-based column IDs)` and append the remaining 72 signed columns in lexicographic order. The SHA-256 of the first covered reference index for each transition, in reference-major order as zero-based little-endian `uint16`, was `75d3869c20fa5b286e419b4d6fb7c5639811b7d0e962fafd58fc6147218dbf49`.

**Verdict:** no counterexample exists in this family, at any length. With the fixed witness table, a forward reference scan and backward recipient traceback take linear time in the number of items for this family. Unrestricted mixed-manna existence and polynomial-time computability remain unresolved by this test.
