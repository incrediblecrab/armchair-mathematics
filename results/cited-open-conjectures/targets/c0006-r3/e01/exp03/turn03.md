REPORT:

**The “ceiling is one vertex too high” hypothesis is false at both tested pairs.** Both unrestricted SAT runs found avoiding colourings. These certify the conjectured **lower bounds**, not equality; neither is a counterexample to Conjecture 4.13.

| \((k,\ell)\) | \(N\) | Red \(\mathrm{MC}_k\) copies / tuples checked | Blue \(\mathrm{AP}_\ell\) copies / tuples checked | Certified bound |
|---|---:|---:|---:|---:|
| \((5,6)\) | 22 | 0 / 26,334 | 0 / 74,613 | \(R_{\rm ord}(\mathrm{MC}_5,\mathrm{AP}_6)\ge 23\) |
| \((4,8)\) | 24 | 0 / 10,626 | 0 / 735,471 | \(R_{\rm ord}(\mathrm{MC}_4,\mathrm{AP}_8)\ge 25\) |

**Colouring certificates.** List the edges \((i,j)\), \(1\le i<j\le N\), in lexicographic order. Read the bits left to right, with `1` red and `0` blue. The counts above were checked on every increasing tuple, using the cycle’s closing edge and only the blue zigzag starting at the smallest vertex.

\(N=22\), 231 binary bits:
```text
000000011111111111011001111111111111110000001111111111111001111111111111111000000011111111111110000011111111111000101111111111001011111111110000111111111000101111111000000111110101111111000111111000001110001111000111001100110100000
```

\(N=24\), 69 hexadecimal digits; expand each digit to four bits, most significant first, retaining leading zeros:
```text
009ffe0dff487ffa402ffcfff489bffffe9007f1afe01fb5fe5fc0b02c3d167cb0000
```
