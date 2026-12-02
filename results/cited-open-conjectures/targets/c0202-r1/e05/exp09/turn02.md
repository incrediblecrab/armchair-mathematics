REPORT:
No counterexample occurs in the \(n=82\) tail from \(01^{81}\) through \(1^{82}\). All **53,634,713,550 nonexempt consecutive pairs** have displayed Hamming distance one.

The 41-bit maximum-rotation-rank DAG accepted exactly \((2^{41}-2)/41+2=53,634,713,552\) half-ranks. At every branching split, I compared the greatest accepted rank on the left with the least on the right. This covers every consecutive pair, including 1,038,134,549 nonunit gaps. Only one pair had an XOR that was not a suffix of ones. This test is exact: \(g(a)\oplus g(b)=d\oplus(d\mathbin{\gg}1)\) for \(d=a\oplus b\), and the lift preserves displayed distance.

The sole failure was the final step **\((01)^{41}\to1^{82}\)**. Its descending half-ranks were \(1,466,015,503,701\to0\), with zero accepted ranks strictly between them. The displayed and minimum rotational distances were both 41. The predecessor is a proper power of the primitive odd-weight word \(01\), so the step is exempt.

The same sole-exception pattern held at half-lengths 11, 17, and 31. This rules out the proposed tail as a source of counterexamples; it does not test the step into the tail, earlier length-82 pairs, or the prime-length graph conjecture.
