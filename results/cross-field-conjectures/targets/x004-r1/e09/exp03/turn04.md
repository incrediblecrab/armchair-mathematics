REPORT:

**The three-lap hypothesis is ruled out.** No path of allocation-changing adjacent swaps can take a bid pair \(r\) to \(\sigma r\) for any nonidentity simultaneous relabeling \(\sigma\). This holds for every \(m\), even from dishonest reports and without requiring best responses. It excludes the proposed counterexample family, not ordinary cycles returning to \(r\).

At \(m=12\), seed 315 gave 128 truths and 349 distinct truth/entry pairs after at most two top-\(h\) moves. The exact search found:

| Proposed period | Oriented entry/target pairs | Required first-lap moves | Furthest reached |
|---:|---:|---:|---:|
| 24 | 978 | 8 | 3 |
| 30 | 2,704 | 10 | 4 |
| 36 | 1,914 | 12 | 5 |

No first lap passed the outside-ownership and three rotated top-\(h\) tests, so there was no candidate for the best-response LP. Even the utility-free relaxation over all relative window layouts stopped short: its maximum depths were 6, 8, and 10, respectively.

**Why relabeling is impossible.** Index the agents by \(i=0,1\), with 0 picking first. Let \(d(x)\) count the items below \(x\) in *both* reports. Construct a labeled order \(S_i(r)\) by reading report \(i\) from bottom to top and inserting each \(x\) with exactly
\[
b_i(x)=\#\{1\le k\le d(x):(m-1-k)\bmod 2=i\}
\]
already-inserted items to its right. This is well-defined since \(d(x)\) never exceeds the number below \(x\) in report \(i\).

Consider an allocation-changing cut by \(i\). Orient it from the side where both reports agree that \(z\) precedes \(y\); the mover swaps adjacent \(zy\) to \(yz\). At the first differing pick both endpoints are available. The removed items are exactly the union \(U\) of the two prefixes above \(z\): no item outside \(U\) could have been picked earlier, and the mover’s prefix is exhausted. If an opponent-prefix item remained, the opponent would next take the same item in both runs, then the mover would take the other endpoint. The bundles would be identical.

Thus \(i=|U|\bmod 2=(m-1-d(z))\bmod 2\). The cut decreases only \(d(z)\), by one, so **only \(b_i(z)\) decreases**, also by one. The opponent’s constructed order is unchanged. For the mover, write \(A=b_i(z)\), \(B=b_i(y)\) before the cut. Since everything below \(y\) in both reports is also below \(z\), and \(y\) itself is below \(z\), we have \(d(y)<d(z)\). The parity just proved gives \(B\le A-1\). Before the cut, inserting \(y\) then \(z\) therefore puts \(z\) left of \(y\), with \(A-1\) original suffix items right of \(z\) and \(B\) right of \(y\). After the cut, inserting \(z\) with digit \(A-1\) then \(y\) with digit \(B\) gives exactly the same order. Hence both \(S_i\) are invariant.

Exact RR computation found zero invariant violations on all 102,810 allocation-changing cuts of normalized profiles for \(2\le m\le8\), and on all 1,161 changing cuts at the sampled \(m=12\) entries. Finally, \(S_i(\sigma r)=\sigma S_i(r)\) by construction, and no nonidentity relabeling fixes a complete labeled order. A strictly profitable first lap therefore cannot reach \(\sigma r\), regardless of its length. **No counterexample to Conjecture 3.15 follows; the conjecture remains open.**
