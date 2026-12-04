REPORT: The transposition half-cycle hypothesis is ruled out for every \(m\). No path of allocation-changing adjacent swaps can take a bid profile \(R\) to \(\sigma R\) for any odd permutation \(\sigma\) of the item names. This holds even from dishonest reports and without requiring best responses.

The exact search tested 512 roots at each size: 256 truthful and 256 reached by one strictly profitable adjacent best response under Borda utilities. For the specified item distances, it covered **1,008,784** shortest half-paths at \(m=12\) and **1,116,080** at \(m=14\) (seeds 3151512 and 3151514). Every path contained a swap that left both bundles unchanged, so none reached the utility-feasibility test.

**Parity certificate.** Let \(H(z)\) count the distinct items ranked above \(z\) in at least one report. Fix a reference order for inversion counts and define
\[
P_1=\sum_z\left\lceil H(z)/2\right\rceil,\qquad
P_2=\sum_z\left\lfloor H(z)/2\right\rfloor,\qquad
I_i=(P_i+\operatorname{inv}(r_i))\bmod 2.
\]
Both \(I_i\) are invariant under every allocation-changing adjacent swap. This was also checked exactly on every cut of every relative report order for \(2\le m\le8\).

To see why, let \(z\) be the endpoint of the swapped pair that the opponent ranks higher. Let \(U\) be the union of the mover’s prefix above the pair and the opponent’s prefix above \(z\). Before the first differing pick, both endpoints are available, so every earlier pick belongs to \(U\). At that pick the mover’s prefix is exhausted. If any item in the opponent’s prefix remained, the opponent would next take the same item in both executions, then the mover would take the remaining endpoint. The bundles and remaining items would coincide, contradicting allocation change. Thus the first differing pick is exactly turn \(|U|+1\).

Only \(H(z)\) changes, between \(|U|\) and \(|U|+1\): the opponent already ranks \(z\) above the other endpoint. If \(|U|\) is even, agent 1 moves and only \(P_1\) changes by one in absolute value; if odd, agent 2 moves and only \(P_2\) does. The mover’s inversion parity also flips, preserving both \(I_i\).

An odd relabeling, by contrast, preserves both \(P_i\) and flips **both** reports’ inversion parities. Hence \(R\) and \(\sigma R\) cannot be joined by strictly profitable adjacent swaps, shortest or otherwise. This eliminates the proposed construction, not cycles that return directly to \(R\); Conjecture 3.15 remains unresolved.
