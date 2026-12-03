REPORT:

**No counterexample: the specified two-run trade loses sets for every admissible \(m,a,b,r\).** The closest it comes, measured in number of sets, is a loss of **52**, uniquely at \((m,a,b,r)=(4,2,3,1)\). With aligned starts, \(B=\{0,1,4,9,10\}\subset\mathbb Z/12\). The exact witness counts are \(N_1=624\) and \(N_{11}=0\), so the requested sum is \(-624\): the trade removes \(624/12=52\) star members, adds none, and leaves **76 sets versus 128**.

For \(m\le108\), there are 130,445 admissible triples. Two counting bounds below settled 125,721 and 4,630 triples, respectively, with losses of at least 65 and 4,301,851 sets. For the remaining 94 triples, the exact three-row transfer trace gave **3,076 strictly negative threshold sums**. Individual increments can be positive: at \((11,4,6,16)\), \(N_{17}-N_{16}=231-132=99\), but the cumulative sum is still \(-276{,}812{,}052\).

The bounds also certify the unbounded range. Write \(n=3m\), \(k=a+b\), \(C=2^{n-k}\), \(h=\lfloor n/2\rfloor+1\), and
\[
q=\left\lceil\frac{m-1}{b}\right\rceil+
\min\left(\left\lceil\frac m a\right\rceil,\,2\left\lceil\frac m b\right\rceil\right).
\]
Every threshold removes at least \(L=C/2^q\) **one-witness** star members. To obtain them, fix zeros at both ends of the prescribed long run’s complement and at gaps of at most \(b\) through that complement. This leaves exactly one long window in its row. Then use zeros either to forbid every \(a\)-window in the third row, or to forbid every \(b\)-window in both other rows. The latter is possible without touching the prescribed short run because \(a<b\).

1. **Orientation bound.** Every set with at least \(h\) witnesses contains more than \(m^2/2\) witness pairs of different row orientations: its three orientation counts are each at most \(m\) and sum to more than \(3m/2\). Each of the \(3m^2\) possible pairs requires at least \(k+b\) points. By translation symmetry, fewer than half of these high-witness sets omit the fixed witness. Thus fewer than \(3C/2^b\) outsiders are added, which is less than \(3L/4\) when \(b\ge q+2\).
2. **Entropy bound.** A uniform high-witness set contains each fixed translate with probability at least \(h/n\), so its restriction to that translate has entropy at most \(1+(1-h/n)k\) bits. Each point lies in \(k\) translates; Shearer’s inequality bounds the number of high-witness sets by \(2^{n/k+n-h}\). When \(k+q+n/k\le h\), this is at most \(L\), and fewer than \(L/2\) are outsiders.

For \(m\ge109\), if the orientation test fails, \(k+q+n/k\) is at most \(43m/30+7\) for \(b=3\), \(5m/4+19\) for \(4\le b\le9\), and \(23m/20+10\) for \(b\ge10\) (using \(b\le q+1\) in the last case). All three bounds are below \(3m/2\), so the entropy test applies. Since \(k\le2m-3\) and \(q\le5m/6+2\), the loss in this range is at least 262,145 sets.

This rules out the proposed trade, not other translate-intersecting families. The result is consistent with the conjectured density \(2^{-|B|}\); it does not prove that density is maximal.
