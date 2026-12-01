REPORT:

**None of the 16 binary quadratic-fiber matroids is a counterexample.** In every case of rank \(n\), the square-free degree of \(H^*\) is \(n-1\), and its Sturm variations at \((-\infty,0)\) are \((n-1,0)\). Thus all \(n-1\) zeros are **distinct and strictly negative**. The forced root at \(-1\) is simple in every case. This rules out the hypothesis for the specified dimensions, not for untested dimensions or arbitrary matroids.

**Exact polynomials.** Each row gives the integer tuple \(a\) specifying the full polynomial by
\[
H^*(x)=\sum_{i=0}^{n/2-1}a_i\bigl(x^i+x^{n-1-i}\bigr).
\]
The Sturm pair applies to the square-free part of that row’s polynomial.

| \(n\) | Form | Fiber | Columns | \(V(-\infty),V(0)\) | \(a_0,a_1,\ldots\) |
|---:|:---:|---:|---:|:---:|:---|
| 6 | + | 0 | 35 | 5, 0 | 7680, 108608, 351048 |
| 6 | + | 1 | 28 | 5, 0 | 3408, 54746, 185184 |
| 6 | − | 0 | 27 | 5, 0 | 3584, 58964, 199868 |
| 6 | − | 1 | 36 | 5, 0 | 8000, 111908, 360128 |
| 8 | + | 0 | 135 | 7, 0 | 53477376, 1163615488, 7140567760, 16816589272 |
| 8 | + | 1 | 120 | 7, 0 | 34873216, 800579568, 5033951830, 11984408182 |
| 8 | − | 0 | 119 | 7, 0 | 36700160, 847914048, 5353753712, 12756762140 |
| 8 | − | 1 | 136 | 7, 0 | 53185536, 1152148768, 7050005212, 16588126804 |
| 10 | + | 0 | 527 | 9, 0 | 6425271074816, 187104094765056, 1752561427863040, 7091095916561600, 13934664739322368 |
| 10 | + | 1 | 496 | 9, 0 | 5088811468800, 151380835535168, 1433740026000324, 5838207408969200, 11508154804143056 |
| 10 | − | 0 | 495 | 9, 0 | 5325759447040, 158868418564096, 1509541300809728, 6156451754022800, 12140973708949392 |
| 10 | − | 1 | 528 | 9, 0 | 6280960704512, 182449982775488, 1704718063508008, 6888795973192000, 13531472260420608 |
| 12 | + | 0 | 2079 | 11, 0 | 12880294934279618560, 467146583510517547008, 5946621284059807096832, 35378871486284657208832, 110741029124414492160960, 193446541127794420980512 |
| 12 | + | 1 | 2016 | 11, 0 | 11253212937251651584, 411479639389777841280, 5260702496261636048240, 31381259163192481628404, 98398643745315010812132, 172041113390996026288100 |
| 12 | − | 0 | 2015 | 11, 0 | 11727373429672771584, 429573470446653800448, 5505471072069998125056, 32897052749199284894208, 103238195404183898484672, 180556548999877467702960 |
| 12 | − | 1 | 2080 | 11, 0 | 12501194325312405504, 452620235138377335808, 5749375937640472174816, 34154559611869446270728, 106827959076607141512632, 186558910354675027917240 |

**How the certificate was computed.** Restricted quadratic forms were grouped by dimension, polar rank, and either the Arf sign of the quotient or a separate type when \(q\) is nonzero on the radical. Hyperplane tables were multiplied in the **full subspace lattice**; codimension-\(d\) flag counts were divided by \(\prod_{j=1}^d(2^j-1)\) before filtering for flats. A subspace was retained exactly when each of its hyperplanes contained fewer selected points. Direct binary rank of the selected vectors independently confirmed this test for every type.

On the retained flats, the bottom row of \(F=Q^{-1}\) was computed from \(FQ=I\), followed by \(H^*=FC\), with \(Q_{UV}=(-1)^d(1+x+\cdots+x^d)\), \(C_{UV}=(-x)^d\), and \(d=\dim V-\dim U\). Palindromicity and \(H^*(0)=(-1)^n\mu(\hat0,\hat1)\) were checked before taking exact rational Sturm remainders.
