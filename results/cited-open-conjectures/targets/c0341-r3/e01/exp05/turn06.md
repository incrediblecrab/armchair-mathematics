REPORT:

No counterexample was found. At \(k=2\), **every eligible nonconstant word of period 2 or 3 admits a \((5:2)\)-coloring** for every repetition count giving at least three sectors. This rules out \(2W>5A\) for *all* nonnegative weights on those graphs: the five color classes are independent and count each vertex twice.

Up to cyclic rotation, the odd-girth filter retained 35,510 period-2 words for \(m\ge2\), and 6,215,497 period-3 words for \(m\ge2\). At period 3 and \(m=1\), all 4,768,437 eligible words were colorable. To certify unbounded repetition counts, the exact coloring transfer used closed walks of two and three periods with the **same boundary state and hub colors**. These concatenate to give every \(m\ge2\). Lengthening a path by two preserves a coloring by backtracking. The search also ruled out every eligible word of periods 4–6 using exactly two distinct sector types.

For words with all sectors distinct, I computed exact fractional optima for 18 sampled words at each period \(4,5,6\), each at \(m=1,2,3,11\): **216 graphs**. The largest optima by period were \(7/3,\ 19/8,\ 26/11\), respectively. The six-sector constant control had optimum \(7/3\).

The closest sampled graph had period 5, \(m=1\), and word
```text
(1,1,2,1,1,3) (3,1,2,2,2,2) (1,3,1,2,1,3) (3,1,1,3,2,1) (3,1,3,1,2,2)
```
The entries are private path lengths for \(x_ix_{i+1},y_iy_{i+1},x_iy_i,y_ix_{i+1},Hx_i,Jy_i\), with indices modulo 5. The graph is planar, has 37 vertices and 55 edges, and has odd girth exactly 7. Number vertices from zero: first \(H,J\), then for each sector \(x_i,y_i\) followed by its path interiors in the listed order and direction. Give weight 2 to vertices \(29,30\), weight 1 to \(0,2,3,8,15,16,22,23,24,25,26,27,33,34,35\), and zero elsewhere. The exact maximum independent weight was 8 for **each** hub mask. Thus \(W=19,\ A=8\); a matching rational fractional coloring certified \(\chi_f=19/8\). The strict test misses: \(2W=38<40=5A\).

The hypothesis is exhausted for periods 2–3 and looks unpromising in the longer words tested. The evidence supports, but does not prove, Conjecture 1.
