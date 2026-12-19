REPORT:

**All eight hosts are excluded.** None contains an XOR-translation-invariant Sperner section \(G\) with \(\operatorname{VCdim}(G)\le7\) and \(\Delta(G)\ge5\). The search covered all 543 compatible two-pin rank-8 hosts up to linear relabeling and complementation, so the exclusion does not depend on identifying the original eight by name.

Eight hosts remained after averaging 1,024 shift orders. At 2,048 orders their exact certificates were:

| Pin masks | Upper bound on \(2048\Delta(G)\) |
|---|---:|
| `0x357`, `0x77b` | 504 |
| `0x13f`, `0x151e` | −1,646 |
| `0x13f`, `0x175e` | −7,236 |
| `0x13f`, `0x1f56` | −9,770 |
| `0x357`, `0x35b` | 2,522 |
| `0x357`, `0x36d` | −3,156 |
| `0x357`, `0x167e` | −5,512 |
| `0x357`, `0x16db` | −4,076 |

In fact **all eight satisfy \(\Delta(G)\le0\)**: their member orbits have even size, and every seven-set orbit has size 16, so \(\Delta(G)=10(|G|-8008)-3h_7(G)\) is divisible by four. Across all 543 hosts, the largest first-successful upper bound was \(5028/1024<5\), for `0x357`, `0x567`.

**Certificate replay.** Label the points \(0,\ldots,15\), with translations \(i\mapsto i\mathbin{\mathrm{xor}}t\). Form \(E\) from both pin orbits and all eight-sets incomparable with every pin translate. Use the natural shift order first; for each subsequent order, shuffle a fresh `list(range(16))` using one continuing `random.Random(1707001)`. Let \(l_\pi\) count shifted host members of size at most six. Partition seven-sets into classes \(C\) under translations and invertible linear relabelings preserving \(E\) up to complementation; let \(c_{\pi,C}\) count shifted host members in \(C\). For a prefix of \(N\) orders, the integer certificate is
\[
N\Delta(G)\le
10\sum_\pi(l_\pi-8008)
+\sum_C\max\!\left(0,\;10\sum_\pi c_{\pi,C}-3N|C|\right).
\]
Indeed, shifted \(G\) retains its size, lies inside shifted \(E\), and consists of sets shattered by \(G\). Averaging the resulting inequalities over host symmetries uses the **same fraction of shattered sets in each class across every order**; it does not assume \(G\) has those additional symmetries. Complementation preserves shattering.

Host size alone excluded 98 cases. Prefixes of \(1,16,64,256,1024,2048\) orders excluded the remaining \(176,181,17,27,36,8\), respectively. No candidate reached the direct-trace or partner test. **No counterexample was found; this construction is ruled out, not the general conjecture settled.**
