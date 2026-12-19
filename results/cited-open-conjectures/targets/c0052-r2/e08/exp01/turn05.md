REPORT:

**The bounded-suffix hypothesis holds.** For every ordered multiplicity profile with \(d=\lfloor N/2\rfloor-i=4\), the pullback of \(L=4g_1-16g_0-g_2\) is coefficientwise nonnegative after inspecting at most **four terminal blocks for even \(N\)** and **five for odd \(N\)**, or evaluating at \(F=x\) if the prefix is empty. Both depth bounds are sharp for this test. **No quartic-row counterexample exists.** This does not settle the conjecture for higher \(d\).

| \(N\) parity | Unresolved suffix counts after successive depths | Exact global minimum of \(L\) | All minimizing profiles | \((g_0,g_1,g_2)\) | \(g_1^2-4g_0g_2\) |
|---|---|---:|---|---|---:|
| Even | \(3,3,1,0\) | 150 | \((8),(1,7)\) | \((1,60,74)\) | 3304 |
| Odd | \(5,6,4,1,0\) | 65 | \((9),(1,8)\) | \((1,26,23)\) | 584 |

Thus \(G(-1/4)=-L/16<0\) on every actual quartic row. If \(g_0g_2>0\), the quadratic \(G\) has one zero in each of \((-\infty,-1/4)\) and \((-1/4,0)\); each lifts to two negative real row zeros. If an endpoint coefficient vanishes, gamma nonnegativity gives real-rootedness directly.

**Reproducible certificate.** At prefix size \(p\), use the basis \(x^e S^{k-h}H^h\), where \(e=p+1-2k\), \(S=y^2+z^2\), and \(H=yz\). Set \(s=N\bmod2\), \(K=4+s\). The three target coordinates are \((k,h)=(K,s+2j)\), \(0\le j\le2\). To rebuild the insertion columns, put
\[
U=\frac{(1+a^2)S+4aH}{(1-a^2)^2},\qquad
V=\frac{(1+a^2)H+aS}{(1-a^2)^2},\qquad f=U^{k-h}V^h .
\]
These are \(B^2+C^2\) and \(BC\) from the maximal-label substitution with \(a=uA\). For a new block of size \(r\), the part staying at \(k\) is \([a^r]f\). The part reaching \(k+j\), for \(1\le j\le\min(r,K-k)\) and \(q=r-j\), is
\[
\frac1j\binom{e+q-1}{j-1}[a^q](ef+af')V^j,
\]
taken as zero if \(e+q<j\). Reading the coefficient of \(S^{k+j-h'}H^{h'}\) gives the transition entry. Insertion never decreases \(k\), so truncation at \(K\) is exact.

Starting with weights \((-16,4,-1)\) on the target coordinates, prepend a block to each unresolved suffix \(\sigma\), writing \(m=\sum\sigma\). For \(r<8+s\), take step-two Newton differences in \(p\) through order \(K-k\), starting at the least \(p\ge\max(1,2k-1,8+s-m-r)\) of the required parity. For **unbounded** \(r\ge8+s\), take mixed step-two differences in \((p,r)\) through orders \((K-k,3K)\), separately on each parity grid. These are polynomial degree bounds, not extrapolated cutoffs: a transition raising \(k\) by \(j\) has \(p\)-degree at most \(j\), and its coefficient extractions on the \(r\)-tail have denominator power at most \(2(k+j)+1\) in \(1-a^2\). Composing with the fixed suffix yields the stated bounds. Empty prefixes were evaluated directly at \(x\).

| Retained Newton coefficients (positive / zero) | Even \(N\) | Odd \(N\) |
|---|---:|---:|
| Finite block sizes | 755 / 1 | 3,041 / 1 |
| Joint unbounded tails | 2,208 / 1,016 | 9,673 / 4,199 |

There were no negative entries in the retained certificates. The depth obstruction is explicit: at prefix size \(5\), the coordinate \(x^4yz\) has pulled-back weight **\(-24\)** after \(K-1\) terminal singletons. This is a negative *coordinate*, not a negative value on an actual tree profile.

Finally, all 32,640 profiles with \(8\le N\le15\) were evaluated exactly. For \(N\ge16+s\), the same certificates, using just the positive integer \(k=1\) coordinate on nonempty prefixes and direct evaluation on empty ones, give \(L\ge1540\) for even \(N\) and \(L\ge6105\) for odd \(N\). This makes the minima in the first table global rather than sampled.
