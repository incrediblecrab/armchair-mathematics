REPORT:

**The seven-triple hypothesis holds:** every 35-term sequence in \(C_4^5\) with exactly seven disjoint constant triples of full affine parity rank has \(N_{20}>0\). This family cannot falsify Conjecture 1.1.

A 4-term zero sum suffices: lift the remaining 31 terms as \((g,1)\) to \(C_4^5\oplus C_{16}\), whose Davenport constant is 31. The resulting nonempty zero sum has length divisible by 16 and at most 31, hence exactly 16. This settles repeated packet parities by taking two terms from each of two triples.

For distinct parities, the 64 normalized lifts give 10 affine orbits. The augmented packet columns span \((\mathbb Z/4)^6\), so their kernel generator \((\sum_i v_i-1,-v_1,\ldots,-v_5,1)\), up to sign and permutation, determines the orbit. Two singleton orbits are settled by the packets alone: at \((w,u)=(2,3)\), \(0+e_1+e_2+v=0\); at \((4,31)\), omitting one \(e_5\) from the 21 packet terms gives a 20-term zero sum.

For the other eight orbits, let \(H_j\) be the extra sums that the packets cannot complete to length 4 or 20, as computed by the stated \(t=0,1,2,3\) test. A possible extra value \(x\) must lie in \(H_1\) outside the packets and, for every \(1\le j\le13\), admit some \(y\in H_j\) with \(x+y\in H_{j+1}\). Split the 14 extras into nine inside and five **distinct** outside, taking from doubled values first. At most two values remain doubled inside, so the nine inside terms have at least seven distinct values.

For each possible inside sum \(a\in H_9\), form a graph on possible outside values. To retain a vertex or pair \(B\), every subset \(U\subseteq B\), of size \(h\) and sum \(s\), must satisfy \(s\in H_h\) and \(a+s\in H_{9+h}\). There must also be at least seven distinct possible inside values \(x\) satisfying, **simultaneously for all** \(U\subseteq B\),
\[
x+s\in H_{1+h},\qquad a-x+s\in H_{8+h}.
\]
Thus any survivor forces a 5-clique: its five outside values pass every pair test using the same seven inside witnesses.

**Exact result:** across the eight orbit representatives, 429 anchor sums gave graphs with 4,019 retained vertices and 81 edges in total. Only \((2,0)\) and \((2,15)\) retained any edges, respectively 75 and 6. Iteratively deleting vertices of degree below four emptied **all 429 graphs**. There is therefore no 5-clique and no surviving sequence. This excludes the specified family, not the conjecture’s other cases.
