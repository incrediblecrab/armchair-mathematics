REPORT:
The 22-vertex hypothesis is **false**, but Conjecture 4.13 is **correct for \((k,\ell)=(3,10)\)**: the ordered Ramsey number is exactly 23.

The unrestricted SAT model found this colouring of \([22]\). Index pairs \(i<j\) lexicographically from bit 0, least significant bit first. Colour a pair red iff its bit is set in `0x11861c1c1e07800fe0fef80c1fcfc0683f971f00e70010fe01e8000`; colour every other pair blue.

An independent enumeration from the mask found **91 red edges, 0 red triangles among 1,540 triples, and 0 blue ordered \(\mathrm{AP}_{10}\) among 646,646 ten-tuples**. Each increasing ten-tuple was tested in rank order \(1,10,2,9,3,8,4,7,5,6\), without imposing the reflected orientation. This proves \(R_{\mathrm{ord}}\ge23\).

On 23 vertices, the supplied blue-edge bound permits at most \(22+21+\cdots+15=148\) blue edges in an avoider, so at least \(253-148=105\) edges must be red. But in a triangle-free red graph, ten red neighbours of any vertex would form a blue clique containing \(\mathrm{AP}_{10}\). Thus red degree is at most 9, allowing at most \(\lfloor23\cdot9/2\rfloor=103\) red edges. This contradiction proves the matching upper bound and rules out this parameter as a counterexample.
