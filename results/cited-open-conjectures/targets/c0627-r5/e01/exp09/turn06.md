REPORT:

**The proposed family is ruled out.** For every \(q=2^a\), every sequence in the hypothesis contains a \(5q\)-term zero sum: this covers both unsplit paddings and every allowed split parameter \(m\) with zero padding. No counterexample was found. This settles the construction, not Conjecture 1.1.

At \(q=2\) and \(q=4\), the exact subset tests covered all \(9{,}999{,}360\) ordered binary bases. At \(q=4\), they certified a 15-term zero sum for every lift modulo 4; even for triangle padding, the test only needed the triangle’s total sum, not its individual vectors. Since the full sequence has length 35 and sum zero, the complement is a 20-term witness.

For larger \(q=2d\), reducing the construction modulo \(d\) leaves \(d\) extra copies of each standard direction and each direction of one second basis \(B\). For \(9{,}633{,}600\) ordered binary bases \(B\), the sums of exactly five of these ten directions attain every binary vector. Thus five \(d\)-copy bundles cancel the carry of a lower-exponent \(5d\)-term witness, lifting it to length \(5q\). For the remaining \(365{,}760\) bases, an exact test over the lifts modulo 4 looked for a 20-term witness that scales by \(q/4\). It succeeded for every unsplit case and every split case except **480 ordered binary bases**.

Those 480 cases fail for a concrete reason. Up to coordinate and column permutations, their parity columns, encoded as five-bit integers, are \((1,2,4,11,25)\) or \((1,2,13,21,28)\). Omit column \(2\) or \(28\), respectively. The other four columns XOR to \(23\) or \(27\), both of weight four. In these cases \(1\le m<q/2\), so each ordinary column has at least \(q/2\) copies. In the closed standard block, exchange \(q/2\) copies of each of the four indicated standard directions for \(q/2\) copies of each retained column. This preserves length and sum. Four retained positions among five contain neighbors: replace one copy of each neighboring column by their single split term. The result is a zero sum of length exactly \(5q-5\), whose complement has length \(5q\).

As an indexed-count check, take \(q=8,\ m=2\), three zeros, and columns \(F=((2,0,1,2,0),(2,3,0,2,2),(1,2,0,2,2),(3,3,0,1,2),(1,2,0,3,1))\). Exact enumeration gave
\[
N_{35}(S)=N_{40}(S)=130{,}168{,}853{,}569{,}922{,}473.
\]
One 35-term witness uses standard counts \((3,3,3,7,3)\), ordinary \(F\)-counts \((4,0,3,3,4)\), one \(f_3+f_4\), and the standard closer. Its integer coordinate sum is \((32,32,8,40,24)\), zero modulo 8.
