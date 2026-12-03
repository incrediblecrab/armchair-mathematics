REPORT:

**No counterexample: all 64 tested port assignments give \(\chi_f(G)=5/2\), strictly below \(8/3\).** Each graph admits five independent sets covering every vertex exactly twice. Thus for every nonnegative weighting of total \(W>0\), the maximum independent-set weight \(A\) satisfies \(8A-3W\ge W/5>0\). The sevenfold crossing-patch hypothesis is ruled out for these assignments, not just for rotation-invariant weights.

| Patch | Vertices in \(G\) | Assignments | Exact \(\alpha(G)\) (multiplicity) | Minimum certificate trace |
|---|---:|---:|---|---:|
| \(P\), one port omitted | 91 | 40 | 38 (36), 39 (4) | 11 |
| \(C-\{11,12\}\) | 112 | 8 | 46 (4), 48 (4) | 15 |
| \(C-\{0,1\}\) | 112 | 8 | 45 (4), 46 (4) | 11 |
| \(C-\{0,4\}\) | 112 | 8 | 46 (4), 48 (4) | 1024 |

**Rebuildable certificate.** Form \(P\) from the pentagon \(0,1,2,3,4\) by adding paths \(4–5–6–0,\ 6–7–8–1,\ 8–9–10–2\). Form \(C\) by matching the pentagon \(11,12,13,14,15\) in order to \((3,5,7,9,10)\). For \(P\), omit any one of these five ports. For the three deletions in table order, use port orders \((3,5,13,15),(6,4,2,8),(1,6,5,3)\). Take every rotation and reversal of each four-port order.

Each integer below encodes two of five colors by its set bits. In increasing surviving vertex order, the four patch templates are:

```text
P:       3 12 17 10 20 3 20 9 18 5 10
C-11,12: 3 12 17 10 20 3 20 9 18 5 10 20 10 5
C-0,1:   3 12  3 24  5 18 12 3 20 17 6 9 20 10
C-0,4:   3 12 18  3 20 9 20 10 17 5 24 6 17 10
```

Use rim masks \((3,12,3,12,17,6,24)\) and inner masks \(s=(20,18,20,18,10,9,5)\). For ports \((a,b,c,d)\), attach \(a_i,b_i\) to inner vertices \(i,i+1\), and join \(c_i\) to \(d_{i+1}\), modulo seven. **Do not retain the old inner chords.**

To verify the table, index a matrix \(T_i\) by the ten two-color masks. Its entry \(T_i[X,Y]\) counts permutations of the five colors on patch \(i\) that make the masks at \(a,b,d\) disjoint from \(s_i,s_{i+1},X\), respectively, and give \(c\) mask \(Y\). The integer \(\operatorname{tr}(T_0\cdots T_6)\) counts compatible assignments around the closed ring. Its minimum was positive in every row. Adjacent masks within each template are disjoint, so choosing a uniform color gives inclusion probability exactly \(2/5\) at every vertex. Conversely, every patch retains a pentagon, on which an independent set contains at most two vertices; hence \(\chi_f\ge5/2\).

The computations support the conjectured bound on this family without settling it in general.
