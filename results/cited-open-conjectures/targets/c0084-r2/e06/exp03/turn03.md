REPORT:

**No separating top exists for any of the prescribed slices, even if the bound on \(\ell(v)\) is removed.** Whenever both intrinsic level-\(k\) elements lie below \(w\in M_J\), at least one level-\((k+1)\) element also lies below \(w\). The proposed counterexample fails at the slice test, before ambient degrees enter.

The search covered eight nonstandard conjugates and 248 pairs \((H,x_0)\). For the 393 tops with \(J=\{a,c\}\) and 241 with \(J=\{a,b\}\), there were 4,765 occurrences with a maximal start, both level-\((k-1)\) neighbors ineligible, and both level-\(k\) elements below the top. **None** gave an exact cut.

| \(J\) | Jointly hidden starts at \(k=3,4,5\), before choosing \(w\) | Exact cuts at any top length |
|---|---:|---:|
| \(\{a,c\}\) | \(12,8,0\) | 0 |
| \(\{a,b\}\) | \(8,4,0\) | 0 |

The unbounded certificate used the greedy Bruhat subword test on the two level-\(k\) elements and all level-\((k+1)\) elements simultaneously. After scanning the fixed suffix \(w_0(J)\) right-to-left, each possible prefix letter \(s\) replaces each residual \(u\) by \(us\) exactly when \(\ell(us)<\ell(u)\). Every nontrivial transition decreases total residual length. Across all six \((J,k)\) choices, the computation evaluated 1,193 distinct residual tuples; none could reach a state where both level-\(k\) residuals were \(e\) and every next-level residual was nonidentity.

For a concrete obstruction, take \(P=\langle a,b\rangle\), \(g=x_0=c\), \(J=\{a,c\}\), \(k=3\), and \(x=ca\). Both upward slice neighbors \(cab,cba\) are ineligible. The top \(w=cbabca\) contains both proposed maxima \(caba,cbab\). But **every** \(w\in M_J\) containing \(cbab\) also contains the next-level element \(cbaba\): its ideal is stable under right multiplication by \(a\).

Thus there was no surviving pair for which to list eligible endpoints or degrees. This rules out the specified family, not the parabolic Lookup assertion in general.
