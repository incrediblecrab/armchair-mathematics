REPORT:

**Neither \(\Omega_7(3)\) embedding in \(\mathrm{Fi}_{22}\) gives a counterexample.** On the 14,080 cosets of one embedding, the exact derangement count and proportion are
\[
D=25{,}508{,}011{,}164{,}480,\qquad
\delta=\frac{934573}{2365440}\approx 0.395095.
\]
The comparison is strict: \(325D-89|G|=2{,}544{,}107{,}731{,}214{,}400>0\). The outer automorphism exchanging the embeddings preserves this count; their class images were not pooled.

**Counting certificate.** In the 3,510-transposition model, the orbit of the 351-line subset gave the 14,080-point action. Let \(a_k\) count elements of its stabilizer \(H\) fixing exactly \(k\) cosets. The computation exhausted 52 full orthogonal conjugacy classes contained in \(H\), accounting for splitting inside \(H\). Their sizes sum to \(|H|=4{,}585{,}351{,}680\). The nonzero entries \(k:a_k\) were:

```text
1:2086250256   2:305690112   3:556792704   4:1084618080
5:197424864    7:198132480   8:10614240    13:18738720
16:52009776    17:45110520   20:26535600   40:1179360
49:1605240     112:26208     128:331695    148:269360
256:22113      1408:351      14080:1
```

For \(k>0\), counting pairs \((g,\omega)\) where \(g\) fixes \(\omega\) and exactly \(k\) points in total gives \(kN_k=14080a_k\), with \(N_k\) the count in \(G\). Thus \(\sum_{k>0}N_k=39{,}053{,}740{,}489{,}920\); subtracting from \(|G|=64{,}561{,}751{,}654{,}400\) gives \(D\). The identity fixes 14,080 points, and the weighted fixed-point sum is \(14080\sum_k a_k=|G|\).

All parent classes of order divisible by 11 are zero classes. I did not recover the complete list of ATLAS class labels. The histogram certifies their **total** size exactly, so that missing list does not affect the exclusion.
