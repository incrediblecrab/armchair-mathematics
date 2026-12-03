REPORT:

**Neither node-2 parabolic action is a counterexample.** The full derangement proportion increases from about \(52.8\%\) at \(q=2\) to \(59.1\%\) at \(q=3\). Both exceed \(89/325\); this excludes the two proposed parameters without settling Question 2.24.

| \(q\) | Ambient semisimple classes | Meet Levi | Miss Levi | Exact \(\delta\) | Exact \(\delta-89/325\) |
|---:|---:|---:|---:|---:|---:|
| 2 | 64 | 27 | 37 | \(268812769/509233725\) | \(129361072/509233725\) |
| 3 | 729 | 262 | 467 | \(4017358591366009/6802282048889600\) | \(2154579814900857/6802282048889600\) |

**Counting certificate.** Below, \(c:m\) means that exactly \(m\) unmarked semisimple classes in the simply connected cover have centralizer order \(c\). Each entry contributes \(m(c_p)^2/c\), where \(c_p\) is the \(p\)-part of \(c\) and \(p=q\) in these two tests.

| \(q\) | Centralizer order : number of unmarked classes |
|---:|---|
| 2 | 39:3, 51:6, 57:6, 63:4, 99:6, 105:6, 2700:3, 423360:3 |
| 3 | 511:42, 656:80, 703:78, 728:44, 784:1, 832:14, 976:72, 1040:72, 1183:11, 1280:14, 1600:8, 1792:1, 74880:14, 115200:12, 550368:2, 551940480:2 |

To reproduce the class identifiers, use Bourbaki simple-coroot coordinates, graph twist \(\theta=(1\,6)(3\,5)\), and \(W_L=\langle s_1,s_3,s_4,s_5,s_6\rangle\). For each of the 25 \(W\)-conjugacy classes of \(v\in W\theta\), enumerate \((qv-I)^{-1}\mathbb Z^6/\mathbb Z^6\) and reduce each point to the closed affine Weyl alcove. Mark its identifier if the torus type intersects \(W_L\theta\). Connectedness of semisimple centralizers makes these geometric identifiers rational class identifiers. **Before filtering, the weights summed to exactly one for each \(q\); the rational-torus average also agreed with \(c_p^2/c\) on every individual class.**

This counts mixed elements, not just semisimple derangements. If \(s\) lies in the Levi, its centralizer intersects the parabolic in a rational parabolic containing a Sylow \(p\)-subgroup of \(C_G(s)\). Thus every commuting unipotent \(u\) can be conjugated there while keeping \(s\) fixed, so \(su\) fixes a coset. If the class of \(s\) misses the Levi, no such \(su\) fixes a coset. The exact derangement masses from **nonregular** semisimple parts were \(172/3675\) and \(746127/26499200\), respectively. The center fixes every coset, so both full proportions pass unchanged to the simple quotients.
