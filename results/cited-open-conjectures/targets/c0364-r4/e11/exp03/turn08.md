REPORT:

**No counterexample.** For the two tested seeds, the one-gap construction is excluded even after arbitrary positive-LR translation at the same rank, provided the translated parent still has exactly four tableaux. Every cut retaining three noncollinear tableaux leaves exactly their triangle as the real fiber. Hence \(H(M)=\binom{M+2}{2}\) for every \(M\ge1\).

The seeds were the logged near miss and \(((8,5,5,4,4,4),(8,8,4,4,4,1,1),(12,9,9,9,9,4,4,4))\). I tested each in rank eight and its conjugate in rank twelve, in all six determinant-normalized boundary orientations. For the unshifted conjugated near miss, only interface 5 distinguishes the four tableaux: its required gaps are \(0,1,1,0\), so it cannot discard just one. Across the translated families there were **31 possible separating interface–letter cases**. Exact linear constraints and integer fifth-tableau obstructions excluded escape both across a triangle edge and out of its affine plane in every case. A tighter cut retaining the same three tableaux cannot change that conclusion.

Separately, 43,056 coefficient-two summand pairs were screened in ranks eight and nine. The 57 distinct cuttable four-tableau parents were already parallelograms; all **66 distinct noncollinear cuts** gave triangles. One reproducible example is the row-2 gap cut \(3\to2\) giving
\[
(\lambda,\mu,\nu)=((6,4,2,2,1),(5,2,1),(6,6,5,2,2,2)).
\]
At scale \(M\), let \(x,y\) count the twos in rows 3 and 5. Row 2 consists of ones, its overlap with row 3 forces \(x\ge M\), and all \(M\) threes must occupy the right end of row 6. The remaining entries are uniquely determined. The column and lattice-word conditions hold exactly when \(y\ge0,\ x\ge M,\ x+y\le2M\), giving precisely \(\binom{M+2}{2}\) tableaux.

The evidence favors KTT. The proposed mechanism is ruled out for these seed translates, not for arbitrary four-tableau parents or collinear survivors.
