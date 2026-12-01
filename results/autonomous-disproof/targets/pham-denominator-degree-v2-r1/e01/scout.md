**The conjecture is false for \(P=WWBBBWWWBB\).** Its unique white run of length three certifies that \(P\) is primitive, so \(|P|=10\). Yet the inverse Bulgarian-solitaire moves give the exact certificate
\[
(1-2x^3-6x^4-9x^5)H_P(x)
=10+7x+16x^2+10x^3-18x^4-49x^5+18x^6+6x^7.
\]
Thus the reduced denominator has degree **at most five**. I do not know a pre-paper reference giving this necklace; the calculation below is an application of the classical transfer-matrix method, as in Stanley’s *Enumerative Combinatorics*, vol. 1.

**From partitions to offset words.** For a rotation of \(P^k\) of length \(q=10k\), write \(b_i=1\) for black and \(0\) for white. The recurrent partition has rows \(q-i+b_i\), omitting zero: applying \(\beta\) rotates the bits. In a partition of length \(L\), a part of size \(t\) can be the new pile of the preceding move exactly when \(t\ge L-1\). Its predecessor is unique: remove that part, increment the \(L-1\) survivors, and append \(t-(L-1)\) ones. In particular, equal parts give **one** move, not two.

Label original rows by \(d_i=i-b_i\). Initially \(L=q-1+b_q\), so the first move permits \(d_i\le 2-b_q\), excluding the **value** \(d_1\), which gives the cycle predecessor. After playing \(d\), the next original offset \(e\) is legal exactly when \(e\le d+2\), by the same inverse rule. At any fixed depth, newly appended ones are too small to play for sufficiently large \(k\): their sizes are bounded by the depth, while the length falls by at most one per move. Thus counting these offset words computes the coefficientwise limit. Distinct inverse paths pruned at the cycle count distinct partitions, since the forward move is deterministic.

**The five-degree transfer.** Split \(P\) into \(WWBBB\) and \(WWWBB\). Their offset lists, up to translation, are \(12234\) and \(12334\). Let \(F\) count paths beginning at \(1\) in a fresh block. In either list the noncrossing paths have length enumerator
\[
A=x+2x^2+5x^3+9x^4+9x^5.
\]
Crossing requires \(4\to6\). Once the path returns to the old block, the unique \(4\) is gone, so it cannot cross again. The old-block contribution to a crossing path is \(1\,w\,4\) before crossing and \(z\) after returning, with \(z\) possibly empty. Here \(w\ne\varnothing\), and \(wz\) uses the middle multiset \(\{2,2,3\}\) or \(\{2,3,3\}\). For lengths \(r=1,2,3\) there are respectively \(2,3,3\) distinct words \(wz\), each with \(r\) choices of split. Hence both blocks have multiplier \(Y=2x^3+6x^4+9x^5\) and the same fresh-block series \(F=A/(1-Y)\).

For reproducibility, the rotation sum is \(H_P=C+EF\). In the unshifted block coordinates, the allowed first offsets for starts at positions \(1,\ldots,5\) are respectively
\[
(\varnothing,\{3\},\{3,4\},\{4\},\varnothing),\qquad
(\varnothing,\{3\},\{4\},\{4\},\varnothing).
\]
Counting words on each remaining block suffix, including the empty word, gives \(C=10+7x+12x^2+14x^3+9x^4\). Counting prefixes ending at \(4\) followed, after the fresh-block excursion, by any word on unused old offsets gives \(E=4x+8x^2+11x^3+9x^4\). Substitution gives the displayed certificate.

**Pre-existing techniques for the other hypotheses.** For \(UUVV\), cyclic-shift decomposition isolates the proposed cancellation: evaluating each four-block numerator at \(Y=-1\) gives zero because each block type occurs once at each parity. For the single-defect family, the relevant classical framework is linear representations of rational series, as in Berstel and Reutenauer’s *Rational Series and Their Languages* (1988). The exact test is to compare the reduced denominator of the rotation **sum** with the least common multiple of the individually reduced denominators. A strict drop detects a pole lost only upon summation. I do not know a pre-paper result establishing such a drop for the proposed prime lengths.
