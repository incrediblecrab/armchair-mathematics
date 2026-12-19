REPORT:
**No counterexample: the \(n=16\) moment-checksum construction is impossible.** For every two distinct signatures \(s,t\), there are shortened permutations with those signatures that differ by a double transposition. A collision-free table would therefore have to assign **4,096 distinct insertion pairs**, but only \(\binom{16}{2}=120\) exist.

The exact computation split the 14 positions and symbols into sets of sizes six and eight. On the six-position part, it enumerated all \(6!\) assignments and their double-transposition neighbors, recording each checksum difference \(d\) using XOR. A split was accepted only if its \(8!\) outside assignments attained **all 4,096 checksums**. Thus, for any recorded \(d\) and any target \(s\), the same outside assignment can shift the two inside checksums to \(s\) and \(s\mathbin{\mathrm{XOR}}d\). Restarting Python’s `Random(1600)` for each modulus and drawing six positions then six symbols from `range(14)` per trial gave:

| Polynomial-basis modulus | Trials to cover all differences | Contributing splits | Nonzero differences witnessed |
|---|---:|---:|---:|
| `0x13` | 12 | 11 | 4,095 |
| `0x19` | 10 | 9 | 4,095 |
| `0x1f` | 14 | 10 | 4,095 |

The collision violates the paper’s uniqueness condition directly. Pick two signatures assigned the same insertion pair. Their witnessed shortened words have the same parity, so the unique even extensions insert symbols 14 and 15 in the same order. The resulting centers satisfy \(f=(a\,b)(c\,d)e\) for four distinct positions. Hence \((a\,b)e=(c\,d)f\): one odd permutation has two transposition–center factorizations. This rules out **every table in the proposed family**, not an unrestricted tiling of \(S_{16}\).
