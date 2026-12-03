REPORT:

**\(A\setminus B\) is empty. In fact, \(A\) itself is empty:** in type \((m_{ab},m_{bc},m_{ac})=(3,4,\infty)\), at every top length, a zero-defect corank-six \(x\) cannot lie below a positive-defect corank-four \(z\). Nor can such an \(x\) have a positive-defect cover. The proposed counterexample mechanism is ruled out.

**Transition-closure certificate** (self-contained replay: turn 5). Both languages use the same canonical \((w,x)\). Each reachable nonsink state was checked on all 18 decorated input symbols; the rejecting sink loops on every symbol.

| Language | Packed start | Reachable nonsink states | Transitions to nonsink | Transitions to sink | Reachable accepting states |
|---|---:|---:|---:|---:|---:|
| \(A\): positive corank-four point above regular \(x\) | 18553054 | 52,373 | 95,441 | 847,273 | 0 |
| \(B\) restricted to regular \(x\): positive corank-five cover | 21584679 | 42,604 | 77,956 | 688,916 | 0 |

SHA-256 of the sorted packed nonsink state IDs, encoded as little-endian 64-bit integers: \(A\): `ee910d1efb287a639a176ba5827da8b77ba736ecc4628fc69348b55bb9fe2868`; restricted \(B\): `e77c4bc9c95c0a62f96784b9e8b6ee1f0e975b76c32fb6098f79d5daf42b4df8`.

The degree detectors counted distinct upward reflection neighbors, capped at \(k+1\) for corank \(k\): each upper element was represented by its unique rightmost reduced subword, and strong exchange enumerated its downward reflection images by single-letter deletion **without requiring the result to be reduced**. Comparability was tested by group equality in \(I_2(3)*_{\langle b\rangle}I_2(4)\), not containment of canonical masks. The cover search was independent of \(z\), so it included covers outside \([x,z]\).

Independent interval enumeration through \(\ell(w)=14\) agreed: **764,476** corank-six pairs under **10,977** tops, of which **395,422** had regular \(x\); none belonged to either language. Combined with the previously reported corank-five exclusion, the closure result rules out a lookup failure at corank six in this type. It does not settle the general parabolic statement.
