REPORT:

No counterexample occurs in the paired two-bank family. For every \(m\ge2\), every allowed shift tuple, and every fiber count \(t\ge2\) with \(k=t+1\), the first heavy arc has deleted-arc minimum internal cut **\(k\), not \(k-1\)**. Thus, whenever the intact digraph is strongly \(k\)-connected, that arc is removable.

For two fibers (\(k=3\)), exact flow gave cut value 3 for all 102,144 tuples with \(2\le m\le8\). A second computation checked explicit disjoint paths for all 327,338,752 tuples with \(2\le m\le40\), factoring the checks by shift pair. The following certificate explains why increasing \(m\) or the fiber count cannot help.

Write \(L=2m\), with indices modulo \(L\) and fiber 0 understood unless marked. The \(+1\) arc switches banks when leaving an even index and stays in the same bank otherwise. Bank \(B\) has same-fiber shift \(s_B\) and shift \(r_B\) to each other fiber; there is also an arc \(X_i\to Y_i\) in each fiber. Delete \(e=X_0\to Y_1\). There are \(t+1\) internally disjoint bypasses:

1. Take \(X_0\to Y_0\to X_1\to Y_1\).
2. In fiber 0, follow \(+s_X\) from \(X_0\) until reaching \(X_a\) with \(2\le a\le m\). This always works: if \(s_X>m\), subsequent steps subtract \(L-s_X<m\) until the index first falls to at most \(m\), hence at least 2. Applying the same construction to \(s_Y\) and reflecting indices by \(i\mapsto1-i\) gives a directed shift path from \(Y_b\) to \(Y_1\) with \(m<b<L\). Join \(X_a\) to \(Y_b\) by following \(+1\) to index \(b\), then switching from \(X_b\) to \(Y_b\) if necessary. Erase any loops. All internal indices lie in \([2,L-1]\), so this path avoids the first bypass’s interior.
3. For each \(f\ne0\), take \(X_0\to X^f_{r_X}\), follow \(+1\) in fiber \(f\) to index \(1-r_Y\), switch to bank \(Y\) there if needed, and take \(Y^f_{1-r_Y}\to Y_1\). Each such bypass has its entire interior in its own fiber.

The matching separator is the full remaining out-neighborhood of \(X_0\): \(\{Y_0,X_{s_X}\}\cup\{X^f_{r_X}:f\ne0\}\), of size \(t+1=k\). After any deletion of at most \(k-1\) vertices avoiding the endpoints, at least one bypass therefore survives and can replace \(e\). This rules out the hypothesis for the whole family; it does not settle the paper’s general \(k\ge3\) question.
