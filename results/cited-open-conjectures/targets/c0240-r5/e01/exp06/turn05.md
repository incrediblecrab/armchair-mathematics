REPORT:

**No counterexample exists for any of the three patterns, for any integer \(m\ge3\).** With \(d=|D|\), the exact maximum family size is \(2^{dm+1}\), giving density \(2^{1-(7-d)m}=2^{-|B|}\). Every maximizing family consists of all sets containing one fixed translate of \(B\). This rules out the proposed hypothesis, not counterexamples for other \(B\).

The certificate uses actual hole sets \(H=G\setminus S\), without assuming profile compression. Record \(J(H)=\{j:H\subseteq A+j\}\). The paper’s condition is exactly \(J(H)\cap J(H')\ne\varnothing\) for every pair. If some \(J(H)=\{j\}\), every hole set lies in \(A+j\), giving the sharp bound immediately. Otherwise, either every hole set admits at least two shift residues modulo 7 (**ambiguous**), or one admits only residue \(s\), forcing every member to admit \(s\) (**common residue**). Rotate \(s\) to zero.

| \((D,e)\) | \(m=3\): ambiguous upper bound | \(m=3\): common-residue upper bound | \(m=3\): canonical size | \(m\ge4\): ambiguous / common upper bounds, in units of \(2^{dm}\) |
|---|---:|---:|---:|---:|
| \((\{0,1,3\},2)\) | 869 | 704 | 1,024 | \(217/256,\ 159/128\) |
| \((\{2,4,5\},6)\) | 491 | 578 | 1,024 | \(105/256,\ 143/128\) |
| \((\{0,1,2,4\},3)\) | 7,358 | 5,779 | 8,192 | \(245/256,\ 163/128\) |

For \(m=3\), I enumerated all subsets of the 21 translates of \(A\), deduplicated by hole set, and recorded every containing translate. The last pattern had 8,282 ambiguous hole sets before checking pair compatibility. Each of the seven cyclic consecutive triples was the exact fibre support of 231 of them. At most three such triples can be represented: disjoint triples use six fibres, but a translate covers only five. This excludes at least \(4\cdot231\) hole sets, giving \(8,282-924=7,358\).

For \(m\ge4\), let \(R_s\) be the hole sets admitting residue \(s\). For \(i\ne j\), direct fibre counting gives \(|R_i\cap R_j|=2^{(d-2)m}(m+1)^v\), where \(v\) counts the exceptional fibres lying in the other shift’s full fibres. Among the 21 residue pairs, the multiplicities for \(v=0,1,2\) were respectively \((7,7,7)\), \((0,21,0)\), and \((0,14,7)\). Summing pair intersections bounds the ambiguous case. The common-residue case is bounded by \(2^{dm}+\sum_{j\ne0}|R_0\cap R_j|\): a hole set admitting only residue zero must leave its exceptional fibre empty or force a single actual translate. After division by \(2^{dm}\), each pair term \((m+1)^v/4^m\) decreases with \(m\), so the table’s bounds at \(m=4\) hold thereafter. Both cases stay strictly below the canonical value of \(2\) in those units.
