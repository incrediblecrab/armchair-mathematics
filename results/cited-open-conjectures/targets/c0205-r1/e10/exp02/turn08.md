REPORT:

**No counterexample exists in the three tested \(k=3,n=14,t=3\) profiles.** Minimality requires all \(h\) heavy arcs to be critical in the same digraph. The exact maxima were:

| \((|X|,|Y|,h)\) | Heavy-forest orbits, up to reversal | Maximum simultaneously critical | Maximum after the component charge bound |
|---|---:|---:|---:|
| \((7,7,10)\) | 646 | 2/10 | 2/10 |
| \((7,7,11)\) | 1,016 | 2/11 | 2/11 |
| \((6,8,11)\) | 1,602 | 3/11 | 2/11 |

The enumeration allowed all degree margins and independent shore interiors. With a three-matching, every heavy-arc witness has \(L\subseteq Y\) or \(R\subseteq X\), so the two shores’ witness masks can be joined exactly. All three unrestricted maxima had attainers passing all 106 vertex-deletion checks. On the 333 charge-admissible forest orbits, an independent enumeration checked 666 RUP refutations.

**The splice fails at connectivity, before minimality.** Of 9,828,000 switch recipes, 95,400 were loopless and simple, including 84,040 with a heavy forest. None was strongly 3-connected, so the splice has no maximum among connectivity passers. Each seed pair starts with four directed cuts of size three: one leaving each copy’s \(X\) vertices and one entering each copy’s \(Y\) vertices. To preserve all four, each switch must use a heavy arc wholly in the copy opposite its light arc. Only two such internal heavy arcs exist for three distinct switches.

**The spread-excess profile does better than the splice, but peaks at 3/11.** One attainer, with \(X=\{0,\ldots,5\}\) and bit \(j\) denoting successor \(j\), has rows  
`[98,545,8216,21,44,26,12672,12608,1061,3075,2690,1666,2076,4448]`.

All 106 deletion sets passed. Its only critical heavy arcs were \(8\to2\), \(9\to0\), and \(13\to5\): after deleting the respective arc, deleting \(\{5,12\}\), \(\{1,7\}\), or \(\{8,12\}\) makes its head unreachable from its tail. The other eight heavy arcs were removable. For example, \(8\to0\) has three internally disjoint bypasses: \(8\to5\to1\to0\), \(8\to2\to3\to0\), and \(8\to10\to9\to0\).

This rules out the tested three-matching cases, not order 14 as a whole. In particular, the \((7,7,11)\) case with \(t=4\) was not tested. The evidence does not contradict the quoted statement or settle the \(k\ge3\) analogue.
