REPORT:

**No counterexample exists in either proposed family.** For both splits \(2+2+2+1\) and \(3+2+2\), every sequence of 27 local terms and two unrestricted terms in \(C_3^7\) has \(N_{15}>0\). Since \(D(C_3^7)=15\), this tests the conjectured critical length \(15+15-1=29\) at \(k=5\).

The exact local enumeration gave maximum lengths **4, 6, 9** for sequences avoiding both 3- and 6-term zero sums in ranks 1, 2, 3, respectively. Thus, if the full sequence contains a 3-term zero sum, removing it leaves at least 24 local terms, exceeding the summed maxima for either split (22 and 21). A disjoint 3- or 6-term zero sum follows. The two blocks realize every multiple of 3 through \(3c\), with \(c=2\) or \(3\). While \(c<5\), at least 17 terms remain; lifting any 17 to \((g,1)\) and using \(D(C_3^8)=17\) gives a block of length \(3j\), \(1\le j\le5\). It either completes 15 or extends the interval of attainable lengths.

For the remaining search, I enumerated all local supports with no zero-sum triple, with each multiplicity 1 or 2, and combined their exact attainable-length profiles:

| Split | Labeled local-multiset tuples of total length 27 tested | Tuples missing 15 without crossings |
|---|---:|---:|
| \(2+2+2+1\) | 6,613,488 | 3,024 |
| \(3+2+2\) | 1,421,920,285,344 | 117,936 |

**Every survivor has the same form up to basis change:** take two copies each of \(e_i\) and \(-e_i\) for \(1\le i\le7\), then delete one copy of \(-e_1\). These cores admit only even zero-sum lengths, and counting the signed-basis cores gives exactly the survivor totals in the table.

For this representative, the four crossing-subset profiles and an independent indexed group-algebra DP agreed on all \(3^{14}=4,782,969\) ordered crossing pairs. Only \(-e_1\) fails to complete 15 as a single crossing. When **both** crossings equal \(-e_1\), the indexed counts using neither, only the first, only the second, and both are respectively **\(0,0,0,13{,}236\)**. The minimum over all crossing pairs on the surviving core was **\(N_{15}=12{,}489\)**, attained by 384 ordered pairs, including \((-e_1,\sum_{i=1}^7 e_i)\).

This closes the two-summand-pattern search at \(k=5\); it does not settle unrestricted sequences in \(C_3^7\) or the general conjecture.
