REPORT:
**All 2,401 swap tuples admit an exact 20:20 bisection with monochromatic components of size at most two.** Every graph was simple, cubic, and bridgeless. This held for all 343 tuples that reused the same position in list B and all 2,058 that used distinct positions. The entire swap family is ruled out as a source of counterexamples; the general conjecture remains open.

**Exact certificate.** Number the hub 0, then number arms A, B, C consecutively in preorder, visiting the floor-sized subtree first. Bit \(v\) of each hexadecimal mask is 1 if vertex \(v\) is black. Every mask below has 20 set bits. For each swap tuple, take the first mask under which every vertex has at most one neighbor with the same bit. This condition is equivalent to every monochromatic component having at most two vertices.

```text
black mask   newly covered tuples
25a9ccf49a   704
3b96237692   572
da4ad8b692   395
c46d277694   271
da4d27496a   182
2d9d275e12   136
da512d4b66    62
2d996cde12    29
5b11ccf49a    22
5b1527693a    13
25ae9361ec     8
2d9ad8b692     4
399bc271ac     3
```

The newly covered counts sum to \(2,401=7^4\), so the certificate can be checked directly on the graphs without a SAT solver.
