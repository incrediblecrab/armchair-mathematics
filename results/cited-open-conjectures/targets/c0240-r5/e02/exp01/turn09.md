REPORT:

**No counterexample: the maximum compatible gain is exactly zero for all fourteen reconstructed targets.** Every target had positive relaxed gain, but none admitted a compatible family larger than the pivot star. The research log does not list its fourteen masks, so this conclusion applies to the explicit targets below; their identity with the original shortlist is not independently confirmed.

Use CRT coordinates \(G=\mathbb Z_7\times\mathbb Z_4\). Set \(P=\{0,\ldots,p-1\}\) for \(p=1,2\), and take \(B=(P\times\{0\})\cup(\mathbb Z_7\times H)\). The computation counted **every nonempty signature** using all 28 translates. Relaxed gain is the exact min-cut optimum before enforcing compatibility between additions.

| Full rows \(H\) | Relaxed gain, \(p=1\) | Exact maximum size, \(p=1\) | Relaxed gain, \(p=2\) | Exact maximum size, \(p=2\) |
|---|---:|---:|---:|---:|
| \(\{1\}\) or \(\{3\}\) | 6,129,146 | 1,048,576 | 5,369,594 | 524,288 |
| \(\{2\}\) | 6,129,144 | 1,048,576 | 5,367,912 | 524,288 |
| \(\{1,2\}\) or \(\{2,3\}\) | 48,134 | 8,192 | 42,102 | 4,096 |
| \(\{1,3\}\) | 16,382 | 8,192 | 22,894 | 4,096 |
| \(\{1,2,3\}\) | 378 | 64 | 330 | 32 |

**Why the gains disappear.** Write \(f=|H|\). If every member has more than \(f\) full rows, there are at most \(\sum_{i=f+1}^4\binom4i127^{4-i}\) members: respectively 97,283, 509, or 1, all below the corresponding star size. Otherwise translate a member with exactly \(f\) full rows so those rows are \(H\). Sharing a witness with that member forces every family member to contain those same rows.

On each remaining row, label its seven positions by \(1,1,1,1,1,1,1\) for \(p=1\), or by \(1,2,1,2,1,2,3\) as binary vectors for \(p=2\). For each \(a\in\mathbb F_2^p\), toggle the positions whose label has dot product 1 with \(a\). The computation checked that every nonzero toggle meets **every** translate of \(B\). Thus two distinct members of one toggle orbit cannot share a witness. Each orbit contains exactly one pivot-star member, because the labels on \(P\) form a basis. Consequently, any \(k\) compatible additions force at least \(k\) distinct deletions.

The star attains \(2^{28-7f-p}\) in every case. This rules out the hypothesis for these targets, not the possibility of a counterexample for another \(B\).
