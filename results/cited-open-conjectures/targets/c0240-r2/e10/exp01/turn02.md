REPORT:

No counterexample: **every four-element \(B\subset\mathbb Z/35\mathbb Z\) has maximum translate-intersecting density exactly \(1/16\)**. The scalar construction succeeded directly on all 76 affine classes, including all 27 previously unflagged classes. None required an unrestricted binary-column search.

**Replayable certificate.** Each string below encodes \(z_0,\ldots,z_6\), one hexadecimal digit per field element, in low-bit-first coordinates \((1,a,a^2,a^3)\) with \(a^4=a+1\). Set \(\omega=a^3\) and \(v_i=\omega^{i\bmod 5}z_{i\bmod 7}\).

`1112229 1122334 1212459 12345fc 1341346 1112244 12478be 111234e 1112626 1124357`

To replay, enumerate the 5,984 four-sets \(B\) containing 0; every four-set is a translate of one. For each \(B\), try the listed strings and units \(u\bmod 35\) until one pair satisfies this test: for **every** \(t=0,\ldots,6\), the four columns indexed by \(uB+t\) have 16 distinct subset XORs. Seven shifts suffice because \(v_{i+7}=\omega^2v_i\). In the listed order the strings certified **37, 13, 9, 5, 4, 3, 2, 1, 1, 1** previously uncovered affine classes, totaling 76.

For the specified \(B=\{0,2,15,21\}\), the proposed \(z=\texttt{1676717}\) works with \(u=1\). Dividing by \(v_t\) and ordering offsets as \((0,21,15,2)\) gives \((1,8,6,2)\) three times, \((1,8,6,12)\) twice, and \((1,8,7,12)\) twice. The first three entries always span \(\{0,1,6,7,8,9,14,15\}\), which contains neither possible fourth entry.

**Why this gives the exact maximum.** Pull the columns back along \(i\mapsto ui\). Their binary row space has dimension four, and no nonzero row-space word vanishes on any \(B+t\), since those columns form a basis. Two distinct family members in the same coset therefore cannot both contain a common translate of \(B\): their indicator difference would vanish there. This bounds the family by the \(2^{31}\) cosets. All \(2^{31}\) sets containing \(B\) attain the bound. Thus this entire parameter range is ruled out as a source of counterexamples; the general conjecture is not settled by the test.
