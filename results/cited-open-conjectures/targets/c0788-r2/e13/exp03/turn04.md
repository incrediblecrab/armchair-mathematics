REPORT:

**No counterexample.** The designated pair misses by exactly \(W-D=-2s\), but another occupancy always gives a zero sum. In fact, the entire length profile \((m-s,m-s,m-s,m-s,4s+1)\) is ruled out for every \(s\ge1\) and \(m\ge4s+3\), regardless of the five distinct fibre positions or run starts.

At the proposed boundary \(m=s(4s+5)\), the exact census over all allowed \((u,v)\) gave:

| \(s\) | \(n\) | Cases | Minimum admissible nonexceptional occupancies | Minimum \(B-E\) |
|---:|---:|---:|---:|---:|
| 1 | 18 | 272 | 59 | 67,108,184 |
| 2 | 52 | 2,550 | 775 | 1,279,279,040,740,107,889,744,033,458 |

Here \(B\) counts subsets cancelling in the quotient, and \(E\) counts those in exceptional occupancies that miss. **\(B-E\) is not the full-coordinate zero-sum count.** Independently computing that count as \(N=[z^nX^0]\prod_{a\in A}(1+zX^a)\), its minimum over all 272 cases at \(n=18\) was **7,456,462**, attained at \((u,v)=(16,9)\).

**Why the exclusion holds for all parameters.** Pair points within each fibre. A pair contributes zero horizontal parity, and its height sum is twice its fibre height. Thus \(m\) pairs whose heights sum to zero modulo \(m\) give an admissible occupancy of \(2m\) distinct points. Once its width \(W\) is at least \(m-1\), varying the selected indices within the runs attains every residual horizontal sum, including the required one.

Write \(L=m-s\) and \(\ell=\lfloor L/2\rfloor\). For **even \(L\)** there are \(2m\) pairs: \(\ell\) per long fibre and \(2s\) in the short one. If at least three heights occur modulo \(m\), discard one pair from each of three long fibres. Every represented height still has multiplicity at least two. By the paper’s Lemma 2.5, failure to find an \(m\)-pair zero sum among the remaining \(2m-3\) pairs would put all but at most one pair on two heights, a contradiction. The selection must use a trimmed long fibre because \(\ell+2s<m\). If at most two heights occur instead, take \(m\) pairs of one height, including all short-fibre pairs if they have that height. The long fibres then supply \(2\ell+s\) or \(2\ell-s\) pairs; neither is divisible by \(\ell\), since \(0<s<\ell\). In both branches a long fibre is partially selected with an even occupancy between \(2\) and \(L-2\), giving \(W\ge2(L-2)\ge m-1\).

For **odd \(L\)** there are \(2m-2\) pairs. If no \(m\)-pair zero sum existed, Lemma 2.5 would put all pairs on two heights, necessarily \(m-1\) on each. But the height different from the short fibre’s has multiplicity divisible by \(\ell\), whereas \(m-1=2\ell+s\) is not. Hence a selection exists. It uses at least two long fibres since \(\ell+2s<m\); both are partial because \(L\) is odd. This gives \(W\ge2(L-1)\ge m-1\).

The negative margin is genuine for one occupancy, but it cannot produce an avoiding set in this family. This does not decide the conjecture for unrestricted sets.
