REPORT:

No counterexample. **At ranks 7 and 8, a hive polytope with a genuinely half-integral vertex has Littlewood–Richardson coefficient at least four.** The bound is attained at both ranks. This rules out the proposed mechanism for base coefficient three, without any bound on partition size.

| Rank | Interior entries | Nonzero parity patterns excluded | Symmetry orbits excluded | Unresolved |
|---|---:|---:|---:|---:|
| 7 | 15 | 32,767 | 5,727 | 0 |
| 8 | 21 | 2,097,151 | 351,615 | 0 |

The exclusion uses exact integer arithmetic. Write the putative vertex as \(H/2\), with \(H\) integral and its boundary even, and let \(R\) take rhombus slacks. For each interior parity pattern, the search starts with the componentwise lower bound \(\ell=(RH\bmod 2)\) on \(RH\). It branches using the exact balance identities among the six slacks around each interior site. Every branch closes for one of three reasons: its bounds contradict a balance identity; a nonzero zero-boundary direction annihilates every potentially tight rhombus, so \(H/2\) is not a vertex; or there are four distinct zero-boundary corrections \(d\equiv H\pmod 2\) with \(Rd\ge-\ell\). In the last case, the four \((H+d)/2\) are distinct integral hives with the required boundary. The last rank-eight orbit, represented by mask 31744, closed with 31,883 four-hive leaves, 6,176 kernel leaves, and 74 contradictions.

**Sharp example.** Take \(\lambda=(3,3,3,2)\), \(\mu=(5,3,3,3,1,1)\), and \(\nu=(6,5,5,4,3,2,2)\), so \(|\nu|=27\). A doubled vertex \(H\), listed by diagonals \(x+y=k\) in increasing \(x\), is
```text
0
12 6
22 18 12
32 28 24 18
40 37 33 29 22
46 45 42 38 32 22
50 50 48 44 38 32 22
54 54 52 50 44 38 32 22
```
Its boundary is even, but \(H(1,3)=37\). All rhombus slacks are nonnegative; 34 are tight, and their interior-coordinate matrix has a \(15\times15\) minor of determinant \(2\). Thus \(H/2\) is a fractional vertex. Direct LR enumeration gives **exactly four** tableaux, with rows separated by `/`:
```text
111/22/33/14/124/35/46
111/22/33/14/125/34/46
111/22/33/24/114/35/46
111/22/33/24/115/34/46
```
At rank eight, \(((4,4,4,3,2,2,1),(4,3,2,2,2),(6,5,5,5,3,3,3,3))\) likewise gives exactly four tableaux and a half-integral vertex, with a tight \(21\times21\) minor of determinant \(-2\).

The evidence supports the conjecture against this specific attack. It does not exclude vertices of denominator greater than two or settle the conjecture at higher ranks.
