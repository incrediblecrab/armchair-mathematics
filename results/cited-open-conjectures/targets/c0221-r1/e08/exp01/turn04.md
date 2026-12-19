REPORT:

No counterexample. For \(G(4,4)\) with ordered column residues \((0,1,2,3)\), the **classical and formal ranks agree in all 267 row highest-weight blocks** at \(t=2,3,4\). All 189 priority shapes with \(\lambda_3\ge2\) already have full classical target rank: there is no harmonic in those blocks to lose.

| \(t\) | Total degree | Shapes | Shapes with \(\lambda_3\ge2\) | Summed target dimension | Summed rank | Surviving multiplicity |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 14 | 47 | 27 | 676 | 630 | 46 |
| 3 | 18 | 84 | 58 | 3,212 | 3,190 | 22 |
| 4 | 22 | 136 | 104 | 12,036 | 12,026 | 10 |

**Exact rank check.** I concatenated all prescribed substitution slots in the semistandard flag-minor bases. The ranks at \(q=0,1,2\) modulo \(65537\) matched block by block. For 248 blocks the modular rank at zero was the target dimension, certifying full rank over both \(\mathbb Q\) and \(\mathbb Q(q)\). For the remaining 19 blocks, I obtained a formal upper bound as follows.

For content \(b=r+4v\), set \(d_b=\prod_i\prod_{u=0}^{v_i-1}(1+q(r_i+4u))\). Scale each source by \(d_b\) and each target by its inverse content factor. This makes the order-four slot constant. In the order-eight slot, substitution into column \(j\) then has coefficient \(1/(1+q(b_j+4))\). Clearing the four denominators in each source block leaves entries of degree at most three. I projected this slot onto the cokernel of the constant slot using an exact integer left-kernel basis. Higher slots add no formal rank by the paper’s commutator relation; they were retained in the classical computation.

For each projected rank bound \(s\), I verified it by source dimension, a common exact left kernel, or exact rational ranks at \(3(s+1)+1\) distinct integers. The last check forces every \((s+1)\)-minor to vanish identically. For example, at \(t=4,\lambda=(20,2)\), the target dimension was 150 and the constant slot had rank 116. The projected rank was at most 33 at 103 integers, while its 34-minors have degree at most 102. The classical modular rank of 149 therefore certifies **exactly one surviving copy** at both zero and formal \(q\).

The proposed loss is ruled out in this census, not merely absent at the sampled parameters. This supports Conjecture 1.1 in the tested sector without settling it elsewhere.
