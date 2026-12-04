REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean verified `QuotaFace.threshold_singleton_bound`: every linear threshold function satisfies \(L\le\sqrt{2d}\), where \(L=\mathrm{singletonSum}(f)\) and \(d=\mathrm{fourierDegree}(f)\). The key fact is that, at a swing of the least-weight coordinate with a nonzero singleton coefficient, two supported Fourier masks cover every contributing coordinate. Both contain the swing coordinate, so together they cover at most \(2d-1\) coordinates.

Lean also verified `TopPartition.complementary_sum_zero`: for every Boolean function and every \(U\) of size \(2d>0\),
\[
\sum_{\substack{S\subseteq U\\|S|=d}}\widehat f(S)\widehat f(U\setminus S)=0.
\]
Thus any nonzero complementary product requires another split of the same \(U\) with opposite product sign. `weighted_opposite_split` verifies the analogue for disjoint masks maximizing a strictly positive coordinate weight.

The sharper threshold proof did **not** compile. Its next step is to finish `SwingBand.two_gaps`: with \(m\) contributing coordinates, the pivotal derivative’s bias polynomial has degree at most \(d-1\), while the threshold swing condition forces zeros at both endpoints of multiplicity at least \(\max(0,m-d)\). This would give \(2m+1\le3d\) and, with the random-walk estimate in that block, \(L\le\sqrt d\) for thresholds.

The global gap is not just that formalization. A \(k\)-bit address function has degree \(k+1\) but \(2^k\) nonzero data-bit singleton coefficients, each \(2^{-k}\). Thus counting contributors cannot extend the threshold proof to arbitrary Boolean functions. A general cover argument needs to control the **singleton mass** left outside the masks, not the number of coordinates left outside.
