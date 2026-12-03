REPORT:

The endpoint perturbation gives **no strict counterexample**. For both \(\delta=0,1\) and every \(m\ge8\), the exact maximum using the 21 allowed shifts is \(2^{7m+3}\), of density exactly \(2^{-|B|}\).

| \(\delta\) | \(b\) | Boundary coordinates | Distinct nonempty witness masks | Exact \(M\) | Threshold \(2^{3-b}\) |
|---:|---:|---:|---:|---:|---:|
| 0 | −14 | 35 | 90 | 131,072 | 131,072 |
| 1 | −20 | 47 | 871 | 8,388,608 | 8,388,608 |

**Exact certificate.** At \(m=8\), direct modular translation and binary elimination gave rank 59 on every one of the 21 windows for each \(\delta\). The same certificate works for all \(m\ge8\): write each point of the window union as \(2mr+x\bmod n\), with \(0\le r<7\) and \(-2\le x\le m+1\). Give it the binary column
\[
e_{r,\,x\bmod m}\ \oplus\ \bigl((\lfloor x/m\rfloor\bmod2)\,v_r\bigr),
\qquad (v_0,\ldots,v_6)=(1,2,4,5,7,3,6),
\]
where the first component uses \(7m\) basis coordinates and the integers encode three additional bits. In each sector, the first \(m\) points of a window supply all \(m\) distinct basis coordinates. In each of its three longer sectors, XORing the first and last columns gives the pure vector \(v_r\). Those sectors are \(j+D\), and the seven corresponding triples all have rank 3. Thus every window consists of \(7m+3\) independent columns.

Color each hole by its column XOR. Two distinct compatible holes have a nonempty symmetric difference inside their shared witness window, so their colors differ. This bounds the family by \(2^{7m+3}\); all subsets of one window attain it. Removing the \(7m+b\) free common coordinates gives the exact \(M\) in the table. The extra endpoint shift at \(\delta=1\) increases the mask count from 90 to 871 but produces no gain over the threshold. This rules out the proposed witness alphabet, not unrestricted translates.
