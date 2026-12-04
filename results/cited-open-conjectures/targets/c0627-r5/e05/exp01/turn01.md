REPORT:

**The \(2r+1\)-triple cutoff holds.** At ranks \(29,35,47\), the cutoffs are \(59,71,95\), below the respective packet counts \(66,80,108\). This retires **every support in all three families**, for arbitrary values of the five extra terms. No counterexample to Conjecture 1.1 was found; sequences below the cutoff are not settled.

**Constructive pairing.** Translate one packet value to zero. The packet values then affinely span \(V=H/2H\), with \(\dim V\le r\) since \(|H/2H|=|H[2]|\le 2^r\). Suppose \(h<\dim V\) disjoint pairs have independent differences spanning \(W\). At least \(2r+1-2h\ge3\) packet indices are unmatched. If two have difference outside \(W\), pair them. Otherwise all unmatched values lie in one \(W\)-coset. By affine spanning, some matched pair \(a,b\) lies outside that coset.

Let \(W_0\) span the other \(h-1\) differences. The unmatched coset splits into just two classes modulo \(W_0\), so two unmatched indices \(u,v\) agree modulo \(W_0\). Replace \((a,b)\) by \((a,u),(b,v)\). Both new differences lie outside \(W\), and their sum is \(a-b\ne0\bmod W_0\). They are therefore independent modulo \(W_0\). Each step increases the pairing size by one, so the construction reaches a basis.

**Complement construction.** The lifted differences \(d_i\) generate \(H\): their subgroup \(K\) satisfies \(H=K+2H=K+4H=K\). Let \(o_i\) be the order of \(d_i\) modulo the preceding differences. Reserve \(o_i-1\le3\) switches for pair \(i\), each with one indexed copy available at either end. Their choices attain a translate of all of \(H\), since the digits \(0\le j_i<o_i\) represent every element as \(\sum_i j_i d_i\).

Delete quotient-zero subsequences from the nonpacket terms until the \(c\) retained terms are zero-sum-free modulo \(H\). They still have the total residue of the sequence. The \(m=\sum_i(o_i-1)\) repeated differences are zero-sum-free in \(H\), by considering the last nonzero digit. Concatenating them with the retained terms is zero-sum-free in \(G\), so \(m+c\le D(G)-1=3r\). The padding budget is therefore sufficient:
\[
3(2r+1)-2m\ \ge\ 3r-m\ \ge\ 3r-m-c\ \ge\ 0.
\]
Take \(3r-m-c\) unused packet indices, then set the switches to hit the exact translated total. This gives a \(3r\)-term complement; its remaining \(4k\) terms sum to zero before as well as after translation.

**Direct certificate at all three ranks.** For \(r\in\{29,35,47\}\), put \(n=(r-5)/3\) and index the standard basis from zero. Form the following \(r\) ordered pairs:
\[
(a_i,b_i)=(e_{i+1}+e_{i+2},\,e_i+e_{i+1}+e_{i+2})
\quad(0\le i\le r-3),
\]
followed by \((e_{r-4},e_{r-2})\) and \((e_{r-3},e_{r-1})\). Triple every endpoint and each of \(e_3,\ldots,e_{n+2}\); append \(0,e_0,e_1,e_0+e_1,e_2\). These are width-three examples of length \(3(2r+n)+5=7r\).

For the complement take \(3-y_i\) copies of \(a_i\) and \(y_i\) copies of \(b_i\), where brackets denote coordinate runs:
\[
y=(1,0,2,\ 0^{[n]},\ 1^{[r-n-7]},\ 2,3,1,2).
\]
Its length is \(3r\). Direct coordinate summation gives
\[
\sum_i y_i(b_i-a_i)
=(1,0,2,\ 0^{[n]},\ 1^{[r-n-4]},\ 2)
=\sigma(S)-3\sum_i a_i \pmod4.
\]
Thus the remaining \(116,140,188\) terms, respectively, sum to zero. The displayed profile alone contributes **\(9^{19},9^{23},9^{31}\)** indexed witnesses: each of the \(r-n-2\) coordinates with \(y_i=1\) or \(2\) contributes \(\binom3{y_i}^2=9\).
