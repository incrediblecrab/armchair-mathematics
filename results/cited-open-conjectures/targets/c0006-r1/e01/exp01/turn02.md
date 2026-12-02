REPORT:
**The ceiling is not one too high in either tested case.** Unrestricted SAT found an avoiding colouring at each size. Independent enumeration of every sorted vertex subset gave these exact counts, testing only the stated alternating path, not its reflection:

| \((k,\ell)\) | \(N\) | Red \(\mathrm{MC}_k\) copies / subsets | Blue \(\mathrm{AP}_\ell\) copies / subsets | Certified lower bound |
|---|---:|---:|---:|---:|
| \((5,6)\) | 22 | 0 / 26,334 | 0 / 74,613 | \(R_{\mathrm{ord}}\ge 23\) |
| \((4,8)\) | 24 | 0 / 10,626 | 0 / 735,471 | \(R_{\mathrm{ord}}\ge 25\) |

**Colouring certificates.** On vertices \(1,\ldots,N\), read one bit per edge \((i,j)\), \(i<j\), in lexicographic order; `1` means red and `0` blue.

\(N=22\):
```text
000011111111111110001000000001111111111110011111111111110101000011111111111111111111111111101010010001111111111000101111111111101011110111110000000111111000111111111000011111110111111111001111111000011110001111001010010101010000000
```

\(N=24\):
```text
000000111111111111001100000000000101111111111000011111111111100110000000000101111111110011111111111100110000010111111111111111111111111001100000000011111111000110011111111001100111111110000000111111010010111111000000110010000011001000111101001111010011001011001000000000000000
```

Both lower bounds reach the conjectured values. This rules out a downward counterexample at these two parameter pairs; it does not establish equality or decide the conjecture for other even \(\ell\).
