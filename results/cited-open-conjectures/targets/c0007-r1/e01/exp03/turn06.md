REPORT:

No counterexample to Conjecture 4.22 was found. The proposed value \(R_{\rm ord}(K_5,\mathrm{AP}_5)=19\) is **ruled out**: an explicit colouring on 19 vertices avoids both graphs, so \(R_{\rm ord}(K_5,\mathrm{AP}_5)\ge20\). For \(\ell=6\), the verified bound is \(R_{\rm ord}(K_5,\mathrm{AP}_6)\ge25\); the search did not decide whether equality holds.

To reconstruct the colourings, list the pairs \((i,j)\), \(1\le i<j\le n\), in lexicographic order starting at index zero. Edge \(t\) is red exactly when bit \(t\) of the hexadecimal mask is 1, counting from the least significant bit.

| \(n\) | Red-edge mask or construction | Red cliques found / sets tested | Blue ordered paths found / sets tested |
|---:|---|---:|---:|
| 19 | `0xaf575f7bfbbf3abff9abfff73ff852ff56fe9bafa0` | \(K_5:\ 0/11{,}628\) | \(\mathrm{AP}_5:\ 0/11{,}628\) |
| 12 | `0x55295ebbc1a0570` | \(K_3:\ 0/220\) | \(\mathrm{AP}_6:\ 0/924\) |
| 24 | Two consecutive copies of the 12-vertex colouring, all cross edges red | \(K_5:\ 0/42{,}504\) | \(\mathrm{AP}_6:\ 0/134{,}596\) |

These are exhaustive counts: on each sorted set the verifier tested all clique edges for red, or just the consecutive edges of the paper’s min–max traversal for blue.

At 25 vertices, the unrestricted SAT searches timed out without a model or a checked UNSAT proof. The closest colouring had red mask `0x9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800`: it had **zero** red \(K_5\) among 53,130 sets but **one** blue \(\mathrm{AP}_6\) among 177,100 sets. That single path disqualifies it. The \(\ell=6\) hypothesis therefore remains unresolved; neither the near miss nor the restricted UNSAT results distinguish 25 from the conjectured 26.
