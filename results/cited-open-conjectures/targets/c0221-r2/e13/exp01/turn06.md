REPORT:

**No counterexample occurs in the proposed blocks.** For \(G(3,5)\) with ordered residues \((0,0,1,1,2)\), the classical and formal ranks agree in all 984 blocks tested: all four swap sectors of every partition of 16 or 19 with three to five parts. This rules out the hypothesis for this profile and these degrees, not Conjecture 1.1 in general.

Of the 984 blocks, 53 were empty and 909 had full classical target rank, certified by elimination modulo \(65537\). Of the 22 remaining blocks, 13 had \(\Delta=0\). The other nine all had negative sign under \((12)\). Their ranks at \(q=1,2\) modulo \(65537\) matched the classical ranks; exact rational elimination then certified equality over \(\mathbb Q(q)\).

The table gives every nonzero harmonic multiplicity. Tuples use sector order \((-,+),(-,-),(+,+),(+,-)\) for swaps \((12),(34)\). The last two columns give **(classical rank, \(\Delta\), formal rank)** for the nine blocks requiring a lift.

| Shape | Harmonic multiplicities, classical and formal | \((-,+)\) | \((-,-)\) |
|---|---|---|---|
| \((14,1,1)\) | \((6,9,2,4)\) | — | — |
| \((13,2,1)\) | \((4,8,1,3)\) | \((118,2,118)\) | \((107,1,107)\) |
| \((13,1,1,1)\) | \((0,1,0,0)\) | — | — |
| \((12,3,1)\) | \((1,4,0,1)\) | \((189,4,189)\) | \((174,3,174)\) |
| \((12,2,2)\) | \((0,1,0,0)\) | — | \((67,4,67)\) |
| \((11,4,1)\) | \((0,1,0,0)\) | — | \((214,6,214)\) |
| \((17,1,1)\) | \((3,7,1,2)\) | — | — |
| \((16,2,1)\) | \((1,4,0,1)\) | \((257,2,257)\) | \((241,3,241)\) |
| \((15,3,1)\) | \((0,1,0,0)\) | — | \((407,6,407)\) |

**Formal-rank certificate.** I used five-row semistandard tableaux, encoding each positive derivative order divisible by three in a sixth column. Substituting column \(h\) for that column gives \(J_h\); weighting by \(1+q\) times the output column total gives the conjugated adjoint from the research log. After swap projection and transposition, write the pencil as \(A+qB\). For a maximal classical pivot minor \(A[I,C]\), set \((Tv)_C=-A[I,C]^{-1}(Bv)_I\) and set the other coordinates to zero. In each of the nine blocks, exact elimination verified \(ATv=-Bv\) on the entire \(T\)-invariant span of \(\ker A\). Thus every classical kernel vector \(z\) lifts to \((1-qT)^{-1}z\), regular at zero. These lifts remain independent, while the classical pivot minor stays nonzero over \(\mathbb Q(q)\), proving both rank bounds. Even the two deficits of six therefore produce no rank increase.
