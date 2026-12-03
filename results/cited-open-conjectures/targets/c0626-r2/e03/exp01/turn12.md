REPORT:

**No counterexample exists on the proposed supports.** For each \(a=2,3,4\), the minimum indexed count \(N_{24}\) among the specified 47-term sequences containing the added point is **exactly 1**. The reflection \(x\mapsto1-x\) gives the same result for \(a=7,6,5\). This closes the hypothesis at \(k=3\); it does not decide the unrestricted conjecture.

The \(2\)-group Davenport formula gives \(D(G)=1+3(8-1)+2(2-1)=24\), so the conjectured threshold is 47. It suffices to find either an 8-sum or a 24-sum: after reserving an 8-sum, any 31 remaining terms lifted as \((g,1)\) contain an 8-, 16-, or 24-sum because \(D(G\oplus C_8)=31\). A 16- or 24-sum finishes; a second 8-sum leaves exactly 31 terms, and every outcome then finishes.

After same-tag pair compression and local 8-sum screening, each projected site has at most nine terms. The search enumerated every projected selection vector of length 8 or 24 within these bounds. The table gives the exact numbers of checks after pruning; **no case remained uncovered**.

| \(a\) | Projected vectors, length 8 / 24 | Independent directions at distinct sites: population/pair checks | Common tag direction: label checks | One exceptional site: label checks |
|---:|---:|---:|---:|---:|
| 2 | 13 / 14,704 | 63,219,487 | 6,056,304 | 1,320 |
| 3 | 13 / 14,685 | 71,900,812 | 3,031,902 | 1,176 |
| 4 | 14 / 14,689 | 75,267,896 | 10,552,386 | 4,578 |

These cases exhaust the tag assignments. If two distinct sites offer independent tag differences, a projected selection taking at least one but not all terms at both sites can realize all four XORs: at each site, switch which member of a differing pair is selected. Componentwise dominance checked for such witnesses over all 36 site pairs. Otherwise all tag differences share one direction, or only one site is mixed. In those cases the search computed the attainable XORs exactly, including selections of odd local length.

**Sharp indexed control.** Let \(e_1,e_2,e_3\) be the order-eight coordinate generators and \(f_1,f_2\) the tag generators. Set \(b=1-(a\bmod2)\). Translate every term of
\[
0^{[24]}\,((a-b)e_1)^{[7]}\,e_2^{[7]}\,e_3^{[7]}\,f_1\,f_2
\]
by \(b e_1\). This places seven terms at the required added point. An independent term-by-term coefficient DP gave \((N_8,N_{24})=(735471,1)\); deleting one translated zero gave \((490314,0)\) at length 46. The unique 24-sum is also visible directly: undoing the translation preserves 24-sums, and \(a-b\) is odd, so no nonzero coordinate can cancel among the available generators. Only the 24 zeros can be selected.
