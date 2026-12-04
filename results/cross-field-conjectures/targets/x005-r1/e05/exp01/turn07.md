REPORT:

**All 111,869 projected profiles passed.** The regenerated certificates give a computer-assisted proof of the tested bound: every Adam-won finite acyclic arena with four target sets of size at most two admits a two-state strategy under Definitions 2.5–2.6. There is no counterexample in this class. By padding, the bound also holds for three target sets on acyclic arenas. The computation does not address cyclic arenas.

The standalone verifier reconstructed all **105 occurrence orders** and **1,006,821 gap closures**, matched exactly one certificate to each expected key, and replayed every controller without a SAT solver. It reached **10,732,905** live `(vertex type, memory bit, actual mask)` triples and checked **197,421,483** transitions. Of these, **46,025,754** entered an uncolored vertex in the source’s post-visit gap, including **42,051,084** between uncolored vertices in the same gap. **No transition reached the full mask.**

| Certificate stream | Profiles | SHA-256 |
|---|---:|---|
| `ordinary.bin` | 106,618 | `ede52d54cedfc4e42e7eaab4c113cddba74442ead29b7c68c916a6b5b9b03652` |
| `edges.bin` | 100 | `e010d556e2e29b6ae7db74315ba8e0f3ae2bfb5b3614f989b55618fe61a3bbba` |
| `dom.bin` | 5,151 | `241e7fed04158746d42eee58bb2fa3b2a8b32dff10948cfdddc2af762c67559f` |

**Why this covers concrete arenas of arbitrary size.** An empty target gives Adam a positional win. Otherwise, after padding singleton targets with unreachable second occurrences and redirecting sink loops to a fresh uncolored terminal, every arena has one of the enumerated orders. Within each gap, backward induction expresses every uncolored winning predicate as unions and intersections of later colored entry predicates and the terminal test. Restricting to prefix masks preserves these operations. It also preserves every successor test: both the actual mask and the selected witness lie in the source’s post-visit domain, hence in the successor’s entry domain; adding the destination color puts the updated mask in its post-visit domain.

At a live vertex and input bit, the certificate supplies a witness \(x\in W(v)\). At an Eve vertex, \(W(v)\) is the intersection of the successor entry sets, so **every** concrete move is authorized. At an Adam vertex it is their union, so **at least one** concrete move is authorized and Adam can fix one. Replay checks every authorized transition using **one fixed output bit per edge and input bit**, never a bit chosen from the actual mask. A history retires only if it still lacks a color with no remaining occurrence; no continuation can then complete it, regardless of subsequent moves or updates.

Turn 6 wrote the streams, `keys.bin`, format specification, generator, and standalone verifier to the runner-local directory `/home/runner/work/_temp/w/k4-replay-nn0_p0el`. `python verify.py` there reconstructs the keys and replays the streams. The key-stream SHA-256 is `a8eae1dbf52eabc856bce3be1771edd3b163874b3809e51140b33a1934ad2308`.
