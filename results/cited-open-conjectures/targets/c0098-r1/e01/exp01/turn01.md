REPORT:

**No counterexample.** For every prime \(p=3m+1\), the proposed family determines exactly \(p+2\) directions. It attains the stronger lower bound in the supplied notes, one direction above the conjectured \(p+1\).

**Exact certificate at \(p=13\).** Here \(H=\{1,5,8,12\}\). Take \(0\) and \(he_i\) for each \(h\in H\) and \(i=1,2,3\). These 13 points are nonplanar because \(0,e_1,e_2,e_3\) form an affine basis. Normalizing each pair difference by its first nonzero coordinate gives:

| Normalized representative | Distinct directions | Unordered pairs per direction |
|---|---:|---:|
| \(e_i\) | 3 | 10 |
| \(e_i-t e_j\), \(i<j,\ t\in\{1,5,8,12\}\) | 12 | 4 |

This accounts for all \(3\cdot10+12\cdot4=78=\binom{13}{2}\) pairs and gives **15 directions**.

The count holds for every parameter: the difference between \(he_i\) and \(ke_j\), for \(i<j\), normalizes to \(e_i-(k/h)e_j\). Each \(t\in H\) occurs for exactly \(m\) pairs, since each \(h\) forces \(k=th\). Distinct coordinate supports cannot coincide, so \(d=3+3m=p+2\).

The moment prediction is exact as well. For \(j\ge1\), \(M_{A,j}=(\sum_{h\in H}h^j)(X_1^j+X_2^j+X_3^j)\). Summing over the cyclic group \(H\) gives coefficient zero for \(1\le j<m\) and \(m\ne0\) in \(\mathbb F_p\) at \(j=m\). Thus \(r=m\) and \(e=r+d-p-1=m+1\).
