REPORT:
**No counterexample at \(n=33\).** Every \(B\subseteq\mathbb Z/33\) with \(3H>2\) admits a binary basis certificate. Together with the minimum-signature bound for \(3H\le2\), this gives \(M_{33}(B)=2^{33-|B|}\) for every \(B\). The general conjecture remains open.

The enumeration found **6,522,554 affine classes** with \(0\le |B|\le16\). Orbit sizes summed to \(\binom{33}{k}\) separately at every size \(k\). The exact \(3H\le2\) filter covered 6,509,056 classes. Of the remaining 13,498, the search found 13,488 vertically equivariant bases and 10 unrestricted bases. All **445,434 translate ranks** were independently checked over \(\mathbb F_2\). No class remained unresolved or needed a second-pin bound.

A reproducible example is \(B=\{t:\text{bit }t\text{ of }63240351\text{ is }1\}\), with \(|B|=16\) and \(H=1487/2048>2/3\). Assign column \(T^{t\bmod3}v_{t\bmod11}\) to residue \(t\), using
\[
(v_0,\ldots,v_{10})=(37315,55692,52133,11987,17944,14660,60002,62810,30704,23977,15368).
\]
On each of the six low bit-pairs, in low-to-high order, \(T(a,b)=(b,a\mathbin{\oplus}b)\); it fixes the four high bits. Every translate has rank 16, certifying the exact maximum \(2^{17}=131072\).

The rank check gives an upper bound because two distinct strings in one row-space coset differ somewhere on **every** translate, so their intersection cannot contain one. A family therefore uses at most one string per coset, and a star attains that bound. The orthogonal code certifies the complementary target, covering sizes \(17\) through \(33\).
