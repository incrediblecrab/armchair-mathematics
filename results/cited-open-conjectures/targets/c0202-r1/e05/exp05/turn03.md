REPORT:

**No counterexample occurs in the specified families.** All 45,561 tested steps had displayed Hamming distance one, so each also gives an edge in the necklace graph.

| Length | Anchor and tested side | Anchors | Open-gap ranks checked | Largest rank gap |
|---:|---|---:|---:|---:|
| 38 | Into odd-weight-root squares | 13,797 | 0 | 1 |
| 38 | Out of even-weight-root squares | 13,797 | 321,930 | 174,763 |
| 39 | Out of even-weight-root cubes | 315 | 4,830 | 2,731 |
| 51 | Out of even-weight-root cubes | 3,855 | 79,670 | 43,691 |
| 57 | Out of even-weight-root cubes | 13,797 | 321,930 | 174,763 |

For every anchor rank \(b\), I found the nearest first-occurrence rank on the tested side among the one-flip candidates \(b\mathbin{\oplus}(2^i-1)\). I then checked every intervening rank \(t\) by rotating \(g(t)\) and computing prefix-parity ranks. **All 728,360 intervening ranks had a strictly lower-ranked rotation.** Thus every one-flip candidate selected was the actual immediate neighbor.

Every odd-root square had predecessor rank \(b-1\). Every even-root outgoing step skipped ranks, and each of the 13,797 even-weight 19-bit roots had exactly the same outgoing gap for its square as for its cube. For example, at \(n=38\), \((0\,1^{18})^2\) has rank \(91{,}625{,}794{,}218\) and successor rank \(91{,}625{,}968{,}981\). Their difference is \(174{,}763\), but their XOR is \(2^{19}-1\), certifying a single displayed flip.

The targeted counterexample search is exhausted. These results support the displayed-word claim on the tested steps; all tested lengths were composite, so they do not directly test the prime-length conjecture.
