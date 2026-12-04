REPORT:

**No counterexample in the tested family.** All 876 odd-girth-nine lifts satisfy \(\chi_f\le 7/3\). Among the 35 cut-irreducible lifts, the largest exact value was \(23/10\): the asymmetric construction matched the best base value but did not improve it. The gap to the conjectured bound is \(1/30\).

The 60 shortest dual slits and 120 relative symmetries gave 7,200 labeled lifts. All were planar, and all had an edge whose two lifted labels differed by at least two. The odd-girth counts were \(380\) at girth 3, \(3{,}309\) at 5, \(2{,}635\) at 7, and \(876\) at 9. Of the 876 eligible lifts, **841 had an explicitly verified \((7:3)\)-coloring via cut reduction**; this did not assume the conjecture for the residual graph. For the other 35, integer terminal-mask colorings and matching exact maximum-independent-weight computations gave:

| Exact \(\chi_f\) | Cut-irreducible lifts |
|---:|---:|
| \(9/4\) | 2 |
| \(16/7\) | 31 |
| \(23/10\) | 2 |

**Rebuildable maximizer.** Sort the normalized edges \(uv\), \(u<v\), of `nx.icosahedral_graph()` lexicographically, starting at index zero. Use the slit through faces
\[
(4,5,6),(3,4,6),(3,4,10),(3,9,10),(7,9,10),(7,8,9).
\]
Terminal \(v\) on sheet \(s\) is numbered \(v+12s\). Lift \(j+30s\) of base edge \(j=uv\) starts at \(u+12s\) and switches sheets exactly when the slit crosses \(uv\). The label strings in this order are `332111344344331323434123411142` and `211322131441341222431334141443`; the second uses the relative permutation \((6,3,9,7,11,4,10,1,2,8,0,5)\). Replace each lift labeled \(p\) by internally private paths of lengths \(2p\) and \(9-2p\). The resulting graph has 444 vertices, 540 edges, and odd girth 9.

For the lower certificate, give weight one to terminals \(T=\{4,7,10,11,14,15,18,20,21\}\), to the even-path interiors on lifts \(J_e=\{26,41\}\), and to the odd-path interiors on lifts \(J_o=\{19,29,44\}\); all other weights are zero. Thus \(W=23\). For any terminal set \(S\) respecting the length-one edges, exact path pricing gives
\[
8+|S\cap T|
-\#\{j\in J_e:S\text{ contains an endpoint of }j\}
-\#\{j\in J_o:S\text{ contains both endpoints of }j\}.
\]
Deleting terminals outside \(T\) cannot decrease this score, so checking the \(2^9\) subsets of \(T\), rejecting unit-edge conflicts, separates **all** 24-terminal masks, including sheet-asymmetric ones. The maximum is \(A=10\), giving \(3W-7A=-1\), not positive.

For the matching upper certificate, the following 24-bit terminal masks give a \((46:20)\)-coloring, grouped by multiplicity:

```text
1: 1068001 1211361 4557958 5465118 5483654 5487750 5749894 5749895 9519796 9663156 11075606 11075614 12881031 13792278
2: 2360168 3055976 4492777 5268506 5268510 5399776 5541353 9284743 11096880 11154257 11377159 11377190 11508481 13648120
4: 2773849
```

Each terminal occurs exactly 20 times. On every lift with label \(p\), the counted endpoint overlap \(r\) satisfies \(20-r\le6p\) and \(r\le6(4-p)\), so the coloring extends along both private paths. Hence this lift has \(\chi_f=23/10\) exactly. The tested two-profile hypothesis is exhausted; the general conjecture remains unresolved.
