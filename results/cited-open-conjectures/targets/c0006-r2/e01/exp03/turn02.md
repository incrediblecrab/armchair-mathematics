REPORT:

**The downward-failure hypothesis is ruled out for all three cases.** At \(N=3k-2\), the unrestricted SAT search found an avoiding colouring for each \(k\). Thus the Ramsey numbers are at least \(23,26,29\), respectively. These lower bounds match the conjectured values; they do not prove equality.

| \(k\) | \(N\) | Blue edges | Blue \(\mathrm{AP}_4\) | Increasing red paths on \(k\) vertices | Red \(\mathrm{MC}_k\) |
|---:|---:|---:|---:|---:|---:|
| 8 | 22 | 36 | 0 | 128 | 0 |
| 9 | 25 | 41 | 0 | 256 | 0 |
| 10 | 28 | 46 | 0 | 512 | 0 |

**Rebuild the colourings.** Let \(r=k-1\). Partition \([3r]\) into consecutive triples \((x_i,y_i,z_i)=(3i-2,3i-1,3i)\), followed by vertex \(N=3r+1\). Colour each triple internally blue. For \(i<r\), join \(s_i\) in blue to both \(x_{i+1}\) and \(y_{i+1}\), where \(s_1=x_1\) and \(s_i=z_i\) for \(i\ge2\). The only other blue edges are \(y_1N,z_1N,z_rN\). All remaining edges are red.

The blue counts were checked over every \(a<b<c<j\), testing exactly \(aj,bj,bc\). For the strictly upper-triangular red adjacency matrix \(A\), the red cycle count was computed as \(\sum_{i<j} A_{ij}(A^{k-1})_{ij}\). Each SAT run added just one cycle clause, on the tuple \((1,6,9,\ldots,3r,N)\).

The construction also explains why the downward failure is impossible for **every \(k\ge3\) at \(\ell=4\)**. A red path on \(k\) vertices must visit every triple and then \(N\). Starting at \(x_1\) forces it through \(z_2,\ldots,z_r\), where the blue edge \(z_rN\) blocks it. Starting at \(y_1\) or \(z_1\) makes its closing edge blue. For blue avoidance, every blue edge \(bj\) is either the first blue edge to the right of \(b\) or the leftmost blue edge into \(j\): this holds within each triple, the links between triples are leftmost into their targets, and at \(N\) only \(y_1N\) needs the leftmost condition. Hence no \(bj\) can have both witnesses \(aj\) and \(bc\) with \(a<b<c<j\).
