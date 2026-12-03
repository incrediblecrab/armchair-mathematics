REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** The amplification step is now Lean-checked: a single balanced Boolean gate satisfying the delay inequalities below implies `¬ P`. What is missing is a gate satisfying them. The searches ruled out several classes of gates for **all** nonnegative real weights, not just for sampled weights.

**Lean result.** The complete proof and its dependencies are the `namespace WeightedGate` block in Turn 19, which compiled with no `sorry` and only linter warnings. Its final theorem has the following exact signature:

```lean
theorem notP_of_delays {ι : Type*} [Fintype ι] (g : Cube ι → Bool)
    (hb : average (fun x => sign (g x)) = 0) (k : ι → ℕ) (H : ℕ)
    (hk : ∀ i, 0 < k i ∧ k i ≤ H) (a b : ℝ) (ha : 1 < a) (hb' : a < b)
    (pos : ∀ i, 0 ≤ fourierCoeff (fun x => sign (g x)) {i})
    (gain : 1 ≤ ∑ i, fourierCoeff (fun x => sign (g x)) {i} / b^(k i))
    (cost : ∀ s, fourierCoeff (fun x => sign (g x)) s ≠ 0 →
      ∑ i ∈ s, 1 / (a^(k i))^2 ≤ 1) : ¬ P
```

The key checked identity is `WeightedGate.coeff_compose`. For disjoint balanced inner gates \(h_i\), write \(S_i\) for the slice of a mask \(S\) in block \(i\), and \(T=\{i:S_i\ne\varnothing\}\). Then
\[
\widehat{f\circ h}(S)=\widehat f(T)\prod_{i\in T}\widehat h_i(S_i).
\]
Here the Boolean outputs of the inner gates are interpreted via `sign`. The checked corollaries `singletonSum_compose`, `degree_compose_le`, and `average_compose` give the singleton recurrence, the support-cost degree bound, and preservation of balance.

In `notP_of_delays`, strong induction constructs a balanced gate \(F_t\) on an actual `Fin n` cube with
\[
b^t\le b^H L(F_t),\qquad \deg(F_t)\le a^{2t}.
\]
For \(t<H\) use a dictator. Otherwise use \(F_{t-k_i}\) in block \(i\). Multiplying `gain` by \(b^t\) proves the singleton bound; multiplying `cost` by \(a^{2t}\) bounds the sum of child degrees on each outer support. Under \(P\) this would give \((b/a)^t\le b^H|C|\) for every \(t\), contradicting \(b>a>1\).

**Bridge from an arbitrary strict witness.** This part is mathematical, not separately Lean-checked. Suppose
\[
\left(\sum_i|\widehat f(\{i\})|r_i\right)^2>
\max_{\widehat f(S)\ne0}\sum_{i\in S}r_i^2.
\]
Replace \(f\) by \(g(x,z)=z f(zx)\). This gate is odd, hence balanced. Each old mask \(S\) becomes \(S\) for odd \(|S|\) and \(S\cup\{z\}\) for even \(|S|\), with its coefficient unchanged. Giving \(z\) weight zero therefore preserves the violation. Flip inputs to make all singleton coefficients \(A_i\) nonnegative.

Rescale the weights so that \(\sum A_i r_i>1\) and every support cost is strictly below \(1\); the strict violation is exactly what permits both. Set weights of irrelevant coordinates to zero. Every remaining coordinate belongs to some support, so its weight is below \(1\). By finiteness and strictness, perturb zero weights to small positive values without losing either inequality. Choose \(1<a<\sum A_i r_i\) and set \(k_i=\lceil\log_a(1/r_i)\rceil\). Then \(k_i\ge1\) and
\[
r_i/a<a^{-k_i}\le r_i.
\]
Thus `cost` holds and \(\sum A_i a^{-k_i}>1\). By continuity of this finite sum in the base, some \(b>a\) still satisfies `gain`; take \(H=\max_i k_i\). This supplies every hypothesis of the checked theorem. Conversely, if no strict weighted witness exists, setting every weight to \(1\) gives \(P\) with \(C=1\). Thus the weighted search is sufficient in principle; the unresolved part is the existence question itself.

**Exact computational exclusions.** These are Python computations with exact certificate checks, not Lean theorems.

| Gate class | What was excluded |
|---|---|
| All gates on at most six inputs | No weighted violation. Through five inputs the slice enumeration certified every case. On six inputs, rational cone certificates closed 90 of 92 sorted odd-support ideals; the other two close by the isolation argument below. |
| All gates with Walsh coefficients in \(\tfrac14\mathbb Z\), in any dimension | No weighted violation. In particular this covers every Boolean cubic, even with unequal weights. |
| Fourier support of affine dimension at most five over \(\mathbb F_2\) | No weighted violation. After pinning zero singletons, the only case beyond five inputs is an odd six-input gate. All 8,299,960 retained slice pairs had rational support certificates. |
| Signed parity on each fiber of an address map of rank at most three | No weighted violation, including after arbitrary invertible binary coordinate changes. The final three \((n,h)\) cases, where \(h\) counts singleton-containing frequency cosets, certified 6,760, 24,842, and 4,989 distinct nontrivial profiles respectively. |
| Quartics with at most two distinct positive weights, through eleven inputs | No weighted violation. The search covered the continuous weight ratio: it split at exact support-cost crossings and tested interior extrema. All 1,475 frontier targets for arities seven through eleven were excluded by integer-checked separation. |

The pinning reduction used here preserves a strict witness: for a zero singleton, first set its weight to zero. The average of the two restricted signed objectives is the original objective, so one restriction is at least as good. Each restricted support is the projection of an original support and hence has no larger cost. Flip signs again if needed.

For the two exceptional six-input ideals, one coordinate occurs in the odd part only as a singleton. Write \(f_{\rm odd}=A x_i+h\), with \(A>0\). Its values lie in \(\{-1,0,1\}\), so differencing the two slices gives \(2A\in\{1,2\}\). If \(A=1\), then \(h=0\). If \(A=1/2\), then \(2h\) is Boolean, and the weighted objective is the mean of \(r_i\) and the objective of \(2h\). The mask \(\{i\}\) and every support of \(2h\) already occur in \(f\). The five-input bound therefore closes this case.

For the quarter-integral exclusion, write each coefficient as \(c_S/4\) and expand it into \(|c_S|\) signed characters. Parseval gives \(k=\sum|c_S|\le\sum c_S^2=16\). The vectors recording negative terms form an affine binary code with weights \((k-4)/2\) or \((k+4)/2\), constant modulo four. Taking mixed second differences of Hamming weight modulo four shows that any two direction vectors have even dot product. Once all \(n\) singletons are nonzero, choosing one copy of each gives a generator matrix \([I_n\mid A]\); self-orthogonality implies \(n\le k/2\le8\). Turn 4 enumerated the remaining frames for \(n=6,7,8\). Every profile surviving Parseval and pair parity either had a rational support certificate or admitted no Boolean signing.

**A further restriction on quartic witnesses.** The integer layer computation in Turns 10–11 gives
\[
\sum_i|\widehat f(\{i\})|\le \frac74
\]
for every Boolean quartic in arbitrary arity. After flips, if the sum were at least \(2\), granularity \(1/8\) would allow selection of at most 16 coordinates already totaling \(2\). Pin the others to retain that signed sum, then flip and pin zero singletons. At most six remaining inputs are impossible since \(\mathbb E|X_1+\cdots+X_6|=15/8\).

For each remaining arity \(7\le n\le16\), the negative-output layer enumerator has the form \(Y(t)=(1+t)^{n-4}Q(t)\) with integral \(Q\) of degree at most four: each monomial of size \(j\le4\) in the \(0/1\) expansion contributes a multiple of \(t^j(1+t)^{n-j}\). The singleton sum satisfies \(8L=2Q'(1)-4Q(1)\). Turn 11 enumerated the integer profiles within layer capacities with \(8L\ge16\). For each coordinate the child profiles satisfy \(P_0+tP_1=(1+t)Q\); over all coordinates the child-zero enumerators sum to \(nY-tY'\). These tests left just one root profile at each of \(n=14,15,16\). Requiring the two orders of restriction on a pair of coordinates to give the same four grandchildren eliminated all three. Hence \(L<2\), and the displayed moment formula makes \(8L\) even, giving \(L\le7/4\).

**What remains open.** A minimal weighted quartic witness, if one exists, has **7–14 positive-singleton inputs**: six are excluded, and fifteen would exceed \(7/4\) by granularity. Turn 12 found ratios up to approximately \(1.20104\) against *necessary* support constraints in this range, but no Boolean truth table realizing one. Those ratios are not counterexamples. The delayed-composition line remains viable; its amplification proof is complete, while neither a realizable violating spectrum nor a general inequality excluding one was found.
