REPORT: The five-rank gap hypothesis yields **no nonexempt counterexample**. At \(n=53\) there is no qualifying gap. At \(n=38\) there is exactly one, centered at \(c=2^{20}\), and its predecessor is the square of a primitive word of weight one.

| \(n\) | Centers tested after exact reduction (\(32\bmod64\) + remaining) | Both endpoints minimal | Consecutive endpoint pairs |
|---|---:|---:|---:|
| 53 | \(3+622\) | 9 | 0 |
| 38 | \(3+303\) | 7 | 1 |

**Why the reduction is exhaustive.** Write \(a=c-2,\ i=c+1,\ b=c+2\), \(q=v_2(c)\), and \(h=n-q\), with bits numbered from 1 at the left. Suppose left shift \(k\) lowers \(g(i)\). Shift \(n-1\) cannot lower it because its last bit is 1. Since \(g(b)\) differs from \(g(i)\) only at bit \(n-1\), and the rotated \(g(b)\) must rank above the rotated \(g(i)\), prefix parity at their first mismatch forces rank bit \(i_k=0\). Thus \(k\ne h\). If \(k<h\), the rotated \(g(a)\) ranks below the rotated \(g(i)\): their first mismatch is at \(h-k\), where the latter has rank bit \(i_h\oplus i_k=1\). Both ranks would then lie in \([a,i)\), whose members agree through bit \(h-1\), a contradiction.

Hence \(s=n-k\) satisfies \(2\le s<q\). After right shift by \(s\), the sole Gray-bit difference between \(g(a)\) and \(g(i)\) moves to \(h+s\). Their rotated ranks therefore share an \((h-1)\)-bit prefix; the endpoint inequalities force it to be the original prefix. In Gray bits this forces the prefix of \(g(i)\) to repeat its last \(s\) bits, \(0^{s-1}1\). Each \((q,s)\) thus determines at most one center. I tested those centers by ranking every rotation; unrestricted enumeration independently matched the reduction for \(4\le n\le16\).

**Exact certificate for the exempt pair.** At \(n=38\), \(c=1{,}048{,}576\), the endpoint words are \(A=(0^{18}1)^2\) and \(B=(0^{17}11)^2\). In left-shift order, each rotation-rank list is two copies of a 19-entry block. For \(A\) the block is \((2^j(c-2))_{j=0}^{18}\); for \(B\) it is \((2^j(c+2))_{j=0}^{17}\) followed by \(274877382654\). Their minima are \(c-2\) and \(c+2\). Left shift 19 sends the words at the three interior ranks \(c-1,c,c+1\) to ranks \(1,2,c-3\), respectively. The endpoints have minimum rotational distance exactly two: they differ in two displayed bits and their weights differ by two.

This rules out the proposed family at both lengths, not other gap shapes or the conjectures in general.
