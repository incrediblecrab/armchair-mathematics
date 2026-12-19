REPORT:

No counterexample exists in the specified two-prime box for \(12\le s\le4095\). Across all 19,692 eligible \((u,v,p,q)\), the lattice filter retained 17,010 exponent vectors, of which 12,749 gave convergents. None had \(M^2>P^3\). **No vector survived at all for \(s\ge96\).**

| Degree bin | Survivors | Convergents | \((p/q,s,k)\) maximizing the original gain among survivors |
|---|---:|---:|---|
| 12–23 | 14,245 | 9,984 | \((17/14,19,40)\) |
| 24–47 | 2,706 | 2,706 | \((5/4,46,28672)\) |
| 48–95 | 59 | 59 | \((3/2,66,418701171875)\) |
| Bins starting at 96, 192, 384, 768, 1536, 3072 | 0 | 0 | — |

The **largest surviving gain** was exactly
\[
\frac{\log(239052158357956575887360)}
     {\log(193040154894010097229360)}
\quad\text{at }17^{19}-40\cdot14^{19}=20277327194748959793.
\]
The **largest threshold score** occurred at a different convergent: \(3^{13}-196\cdot2^{13}=-11309\), with \(196=2^2 7^2\). Its exact certificate is
\[
\frac{M^2}{P^3}
=\frac{1594323^2}{13299384^3}
=\frac{94143178827}{87122597126668913152}<\frac14.
\]

The filter is exhaustive for a win: \(M^2>P^3\) forces \(\lvert\log(p^s/(kq^s))\rvert<|d|/M<q^{-s/3}\), so certified rounding puts its last lattice coordinate within \(3H+1\). For scales \(B\ge2^{80}\), every retained vector would induce a nonzero vector in the \(2^{80}\)-scale lattice with squared norm at most \(512626701\); the certified length lower bound across all those lattices was \(2449111\), already larger than that radius.

The larger-numerator reading is excluded here too. A win with \(c=M+|d|\) would force \(|d|<M\) (otherwise \(c^2\le4|d|^2<P^3\)). Thus \(c<2M\), giving the same residual filter since \(pkq>2^{2/3}\), but also requiring \(M^2/P^3>1/4\), above every survivor. This family is exhausted in the tested range; it does not settle the conjecture outside it.
