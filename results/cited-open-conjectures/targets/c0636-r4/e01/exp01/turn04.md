REPORT:

**No counterexample occurs in the proposed band \(L_3\le t<L_4\), for any \(n\).** The endpoint was the worst degree in every band tested, but the adverse ratio stayed below one. This rules out the band, not the full conjecture.

The exact four-product computation covered **3,133,221** folded degrees for \(2\le n\le500\); the folded band is empty for \(n=1\). Every coefficient was strictly positive. The ratio \(R=(A_1+A_3)/(A_0+A_2)\) increased strictly with \(t\) in each band, and its endpoint value decreased strictly with \(n\). The largest observed ratio had the exact tuple
\[
(n,t,A_0,A_1,A_2,A_3)=(2,209,6845845,7562050,1787987,51787).
\]
Thus \(R=7613837/8633832<1\) and \([q^{209}]P_2=1{,}019{,}995\). In the previously unresolved range \(61\le n\le500\), the maximum was already below \(3\times10^{-10}\), at \((61,6109)\).

**Uniform exclusion beyond the scan.** For \(m\ge305\), one can show the stronger inequality \(A_1+A_3\le A_0\) throughout the band. First omit \(S\) and fix a degree \(s\le T=20m+9\). An object from adverse layer \(r=1\) or \(3\) is uniquely determined at weight \(s-L_r\) by a multiplicity vector with respective ordered part weights
\[
D_1=(6,4,5,\ldots,m-1),\qquad D_3=(2,3,3,4,\ldots,m-3).
\]
For \(D_1\), the initial 6 records pairs of threes; the remaining weight determines the unpaired three by parity and then the number of twos. For \(D_3\), the remaining weight determines the omitted multiplicity of one color of twos.

Re-encode the vector with weights \(E=((j)_{4\le j\le m,\ j\ne11},132)\), representing its **last** coordinate by groups of twelve elevens. Coordinatewise, \(4E\le5D_1\) and \(E\le2D_3\). Add \(h\) elevens, choosing \(h\in\{0,\ldots,5\}\) for layer 1 or \(h\in\{6,\ldots,11\}\) for layer 3 so that the remaining weight is divisible by six. There is room for at least 12 more units of weight: even at the worst degree \(s=T\), the padding slacks are
\[
4(T-55-12)-5(T-L_1)=5m-272>0,\qquad
T-121-12-2(T-L_3)=10m-130>0.
\]
Fill the remainder with twos. The number of elevens modulo twelve recovers \(h\), hence the layer, and the quotient recovers the last coordinate. The encoding is therefore injective. Its outputs have no threes and a positive multiple of three twos, at least six, so **none** is in the image of Lemma 3.2’s injection. Consequently \([q^s](1-q)H_m\) covers both adverse layers together for \(2\le s\le T\).

Restoring \(S\) preserves the inequality: the sole defect at \(s=1\) is compensated exactly as in Theorem 3.3, since \(a+1\) and \(b+1\) lie below \(L_1\) and each has unshifted surplus at least one. Hence \([q^t]P_n\ge A_2>0\) throughout this band for \(n\ge61\): \(t-L_2\ge5m+3\) is representable by twos and threes. Together with the finite computation for \(n\le60\), this eliminates the proposed counterexample mechanism.
