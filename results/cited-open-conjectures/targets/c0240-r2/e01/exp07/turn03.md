REPORT:

**No counterexample exists in the proposed two-arc omission-budget family.** For \(a,b\ge1\) and \(a+b+1\le n\le56\), the exact search found **114,436,766** parameter choices passing the strict size screen, after symmetry reductions. Every one admitted a bad cyclic intersection. Direct enumeration of zero sets independently matched all 220 automaton profiles checked through \(n=9\).

The strongest valid family found for noninterval \(B\) with \(|B|\ge4\) and both budgets positive and nonvacuous had \((n,a,b,m,r,s)=(13,3,1,6,1,1)\). Its size was \(56\), only \(7/64\) of the conjectured maximum \(512\).

**An all-\(n\) reduction rules out a later reversal.** Write \(k=a+b\). Any zero set using at most \(2r,2s\) positions on the respective arcs is realizable as the omissions of an intersection: split its zeros between two members on each arc. Thus a cyclic word with no isolated zero and no one-run longer than \(k\) certifies a bad pair. It avoids both \(1^a01^b\) and \(1^{k+1}\), accounting for either value at the hole.

On an arc of length \(x\ge2\) with budget \(t\ge1\), construct such zero blocks as follows:

- If \(2t\ge x\), use all zeros and set \(G=0\).
- If \(2t<x\) and \(t=1\), center a block `00`, leaving end runs of length at most \(G=\lceil(x-2)/2\rceil\).
- Otherwise start with `00` and use \(t\) blocks `00`, distributing the \(x-2t\) ones evenly after them. Each one-run has length at most \(G=\lceil(x-2t)/t\rceil\).

In each case \(H(x,t)\le2^{x-G}\). The first two cases follow directly. For the third, at fixed \(G,t\) the binomial tail \(H(x,t)/2^x\) is largest at the shortest length \(x=(G+1)t+1\). Increasing \(t\) by one then appends \(G+1\) bits. The gain from old weight \(t+1\) is at most \(\binom{x}{t+1}\le G\binom{x}{t}\) extensions, while old weight \(t\) alone loses \((2^{G+1}-G-2)\binom{x}{t}\) extensions, at least as many. So it suffices to check \(t=2\), where \(H(2G+3,2)=2G^2+7G+7\le2^{G+3}\) for \(G\ge1\).

Joining two constructed arcs gives cyclic one-runs of length at most \(G_1+G_2\). The strict size screen implies \(G_1+G_2<k\), so this gives a bad pair. A forced arc can likewise use all ones with \(G=x\), or an unrestricted singleton can use zero with \(G=0\), whenever the other arc starts with `00`.

The only remaining case that can pass the screen has one arc of length \(d\ge2\) with budget one, and the other forced or an unrestricted singleton. Put \(h=n-k\). For validity, every realizable pair of zeros must fit in a translate of the \(h\)-point complement of \(B\). Fixing the first zero leaves at most \(D=1+h(h-1)\) possible positions for the second, by counting differences. With the other arc forced, this gives \(d\le D<2^h\), so the family size \(d+1\) cannot beat the bound. With an unrestricted singleton, it gives \(2^{h-1}<n\le D\), since the family size is \(2n\). This is impossible for \(h\ge6\): \(D(6)=31<32\), and \(D(h+1)<2D(h)\) thereafter.

The singleton residual consists of just **4, 16, and 34** patterns up to reflection for \(h=3,4,5\), respectively; none occur for \(h\le2\). Enumerating zero triples consisting of the singleton and two other points found at least **3, 16, and 93** triples hitting every translate, respectively, for each pattern in those groups. Each such triple gives a bad pair directly from the definition.

This rules out the tested construction, not counterexamples from other families.
