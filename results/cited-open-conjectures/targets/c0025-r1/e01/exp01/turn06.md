REPORT:

**Six of the seven proposed coset actions are ruled out as counterexamples.** Four Mathieu-stabilizer actions gave exact derangement counts, and two Fischer actions gave exact rational lower bounds above \(89/325\). The remaining action, \(\mathrm{Fi}_{24}'/\mathrm{Fi}_{23}\), is unresolved. No counterexample was found.

| Coset action | Degree | Derangements \(D\) | \(\delta=D/|G|\) | \(325D-89|G|\) |
|---|---:|---:|---:|---:|
| \(\mathrm{HS}/M_{22}\) | 100 | 22,562,694 | \(16279/32000\) | \(+3,385,547,550\) |
| \(\mathrm{McL}/M_{22}\) | 2,025 | 423,087,104 | \(300488/637875\) | \(+57,569,916,800\) |
| \(\mathrm{Co}_3/M_{23}\) | 48,600 | 307,539,416,954 | \(86826487/139968000\) | \(+55,827,078,126,050\) |
| \(\mathrm{Co}_2/M_{23}\) | 4,147,200 | 28,781,154,307,829 | \(16251357599/23887872000\) | \(+5,588,692,653,276,425\) |

**Certificate for the four exact counts.** GAP and CTblLib were unavailable, so these are fixed-coset certificates rather than lists of missed ATLAS classes. In integer Leech-lattice coordinates, put \(v_i=\mathbf1+4e_i\) and \(w_i=\mathbf1-4e_i\). The four ambient groups in table order fix \((v_{23},v_0)\), \((v_{23},w_0)\), \(v_{23}\), and \(w_{23}\), respectively. The chosen coset base point is \(w_{23}\) in the first three actions and \(v_{23}\) in the fourth.

For \(h\in H\), let \(F(h)\) be its number of fixed cosets. Count each incidence of a nonderangement with a fixed coset with weight \(1/F(h)\). Each nonderangement then contributes exactly one, giving
\[
\delta=1-\frac1{|H|}\sum_{h\in H}\frac1{F(h)}.
\]
The following rows give all inputs to that sum. Each column represents \(n\) stabilizer elements; classes are combined only where their fixed counts agree in both actions.

```text
M22 order    1     2      3      4      4      5      6       7      8     11
n            1  1155  12320  13860  27720  88704  36960  126720  55440  80640
F in HS    100    20     10      8      4      5      2       2      2      1
F in McL  2025   105     27      9      9      5      3       2      1      1

M23 order       1      2      3       4       5       6        7        8       11       14       15      23
n               1   3795  56672  318780  680064  850080  1457280  1275120  1854720  1457280  1360128  887040
F in Co3    48600   1080    162      48      20      18        6        4        2        2        2       1
F in Co2  4147200  15360    864     192      40      48        8        8        2        2        4       1
```

**Fischer actions.** For \(\mathrm{Fi}_{22}/(2\cdot\mathrm{PSU}_6(2))\), the certified interval is
\[
\frac{6644707129}{15061606560}
\;\leq\;\delta\;\leq\;
\frac{125168412794939197}{254650458092073120}.
\]
The lower endpoint is already above \(0.441\). For \(\mathrm{Fi}_{23}/(2\cdot\mathrm{Fi}_{22})\),
\[
\delta\;\geq\;\frac{6997359338073767779}{22453189876508751360}>0.311.
\]
These bounds do not assume an unverified fusion. In the first stabilizer, if a quotient element fixes \(q\) singular lines and \(b\) noncommuting pairs, its two lifts fix \(1+q+2j\) and \(1+q+2(b-j)\) points for some \(0\le j\le b\). Bounding the reciprocals and summing over the complete class mass gives the first interval. The second bound uses the commuting neighbors in the \(\mathrm{Fi}_{23}\) action, on which the stabilizer acts through \(\mathrm{Fi}_{22}\).

For \(\mathrm{Fi}_{24}'/\mathrm{Fi}_{23}\), the analogous incidence argument gives only \(\delta\ge 1/4\), below the threshold. An order-11 shortcut does not close the gap: \(11\) **does** divide \(|\mathrm{PSU}_6(2)|\). Thus the six exclusions support the proposed inequality in those actions, but the verified class-fusion sweep, including missed class labels, centralizer orders, and comparison of distinct fusion images, was not completed.
