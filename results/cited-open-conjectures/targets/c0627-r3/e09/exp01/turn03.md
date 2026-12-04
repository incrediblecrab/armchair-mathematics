REPORT:

**No counterexample exists in the proposed family.** For every admissible 25-term cube block \(B\), **any nine additional terms** in \(C_5^4\) already force a 20-term zero sum. Thus no 11-term extension survives.

The enumeration found **8,031,504** labelled blocks, forming **23,407** classes under coordinate permutations and reflections. Since \(\sigma(B)=0\), a \(j\)-term sum from \(T\) equal to a \((5+j)\)-term sum from \(B\) gives a zero sum of length \(25-(5+j)+j=20\). Three exact checks covered all classes:

| Classes | How an extension forces a 20-term zero sum |
|---:|---|
| 23,125 | \(\Sigma_{5+j}(B)=C_5^4\) for some \(2\le j\le7\), so any \(j\) extension terms suffice. |
| 281 | \(\Sigma_{10}(B)\) contains the kernel of a nonzero linear functional. Exhaustive enumeration in \(C_5\) confirmed that any nine projected terms contain five summing to zero. |
| 1 | Unrestricted multiset enumeration found \(1,188,1690,171,15,1,0\) avoiding extensions at lengths \(0,1,\ldots,6\), respectively. |

The last block has multiplicities \((3,4,0,0,4,0,4,0,4,0,4,0,0,0,1,1)\), with site \(v\) given by its four bits, least significant first. Its unique surviving five-term extension is one zero and four copies of \(e_1=(1,0,0,0)\). The exact indexed coefficient \(N_{20}\) is **0** there; appending any one of the 625 group elements raises it to **at least 6**.

This rules out the cube-block hypothesis, not a counterexample with a non-cube block. It does not establish \(s_{20}(C_5^4)=36\).
