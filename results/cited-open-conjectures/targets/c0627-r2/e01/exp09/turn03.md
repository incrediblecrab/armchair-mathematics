REPORT:

**The periodic thin-layer construction is ruled out.** For every \(q=3^a\ge 9\) and \(r=6m+1\) with \(m\ge1\), it contains an explicit \(rq\)-term zero-sum subsequence. For the first object, \(q=9,\ r=k=7,\ |S|=119\), the exact indexed count is
\[
N_{63}(S)=7{,}436{,}462{,}360{,}182{,}695{,}244{,}780{,}610{,}208.
\]
This is the degree-63 coefficient of the cyclic trace, weighting each local choice by the product of its three binomial multiplicities.

**Certificate for the whole family.** Number sites from zero, with thin types cycling \(X,Y,Z\). Read each triple below as counts of \((X_i,Y_i,Z_i)\) **in units of \(q/3\)**. Concatenate \(P\), then \(2(m-1)\) copies of \(B\), then \(F\).

| Block | Triples in site order | Total units | Modulo-3 state: start → end |
|---|---|---:|---|
| \(P\) | \((0,1,2),(0,0,0),(2,2,0)\) | 7 | \((0,2)\to(2,0)\) |
| \(B\) | \((0,2,2),(1,0,0),(2,2,0)\) | 9 | \((2,0)\to(2,0)\) |
| \(F\) | \((0,2,2),(2,0,2),(2,2,0),(0,0,2)\) | 14 | \((2,0)\to(0,2)\) |

Each step satisfies \(u+x+y+z\equiv0\pmod3\) and moves to \((v+y,z)\bmod3\). The path closes, and \(1+q/3\equiv1\pmod3\), so scaling the counts by \(q/3\) makes every coordinate sum divisible by \(q\). No thin copy is used; each thick count is at most \(2q/3\le q-1\). The length is exactly \((7+18(m-1)+14)q/3=rq\). At \(q=9,r=7\), the unreduced coordinate sums are \((9,27,36,18,18,36,36)\).

Thus unbalanced site counts defeat the proposed obstruction at every parameter in the family. This gives no counterexample and does not settle Conjecture 1.1 for other sequences.
