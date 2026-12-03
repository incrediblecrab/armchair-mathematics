REPORT:

The construction gives a **noncanonical tie for every \(m\ge1\)**. In fact, the exact maximum for these targets is \(8\cdot2^{7m}\): even changing the family while keeping \(B\) fixed cannot produce a counterexample.

**Pair certificate.** Put \(g=2m\), \(K=\langle g\rangle\), \(D=\bigcup_{r=1}^m(r+K)\), and \(C=D\cup\{0,g,3g\}\). Take all subsets of the seven maximal holes \(H_i=D\cup\{ig\}\), \(i\in\mathbb Z/7\). For \(d=j-i\bmod 7\), set
\[
(a_0,\ldots,a_6)=(0,0,1,0,3,3,1).
\]
In each case \(a_d,a_d+d\in\{0,1,3\}\pmod 7\). Thus \(H_i\cup H_j\subseteq C+(i-a_d)g\), certifying the required intersection of their complements. No shift covers every hole: their union has \(7m+7\) points, whereas \(|C|=7m+3\).

There are exactly \(2^{7m}\) choices on \(D\) and eight choices on \(K\). The slack is \(|C|-|H_i|=2\), and the density is exactly \(2^{3-7m}=2^{-|B|}\). At \(m=1\), for example, \(B=\{4,8,10,12\}\subseteq\mathbb Z/14\) and the family has 1024 members.

**Upper-bound certificate.** Partition the group into pairs \((r+kg,r+m+kg)\), \(0\le r<m,\ 0\le k<7\). Color each hole by its \(7m\) pair parities and one three-bit checksum: XOR \(v_k\) for each second point it contains, using \(v=(1,2,4,5,7,3,6)\).

Every \(D+t\) takes one point per pair, since its \(m\) consecutive cosets take exactly one of \(r,r+m\) modulo \(2m\). Hence \(C+t\) contains both points in just three pairs, with indices \(a,a+1,a+3\bmod7\). Two holes inside \(C+t\) with equal parities can differ only by whole pairs among those three. Their labels are distinct and nonzero, and the seven triple XORs, in order of \(a\), are \((6,1,2,4,5,7,3)\). Thus any nonempty difference changes the checksum. Compatible distinct holes must have different colors, giving the matching bound of \(2^{7m+3}\) for every \(m\), without assuming the general conjecture.
