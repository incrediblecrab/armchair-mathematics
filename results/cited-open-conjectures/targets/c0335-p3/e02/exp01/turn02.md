REPORT:

**No counterexample.** At \(\Delta=3,\ n=90\), all 17 rooted symmetry classes obtained by deleting one leaf from each of four distinct parents have larger distance spectral radius than the complete tree \(C\). The closest rival keeps all four vacancies in one depth-2 subtree. Its spectral gap lies in \([337279,337280]/10^6\).

Number the 48 bottom leaves from 0 to 47, left to right. This rival \(T\) deletes \(\{41,43,45,47\}\); \(C\) deletes \(\{44,45,46,47\}\). An exact certificate is
\[
\rho(C)\le U_3(C)=\frac{21354765077}{33205995}
<\frac{188796431197}{293428835}=L_3(T)\le\rho(T),
\]
where \(L_t,U_t\) are the minimum and maximum coordinate ratios of \(D^{t+1}\mathbf1\) to \(D^t\mathbf1\).

The full search covered **939 rooted symmetry classes** at heights 5 and 6 with \(r=4,5,6\) deletions and at least two singly depleted parents. Every class satisfied \(L_4(T)>U_4(C)\). Enumeration combined unordered child patterns; the orbit sizes in each group summed to the independent count of labeled deletions. The table gives the class count and the integer \(m\) such that the **minimum spectral gap** in that group lies in \([m,m+1]/10^6\), certified at \(t=20\).

| Deleted leaves \(r\) | Singly depleted parents | Height 5: classes; \(m\) | Height 6: classes; \(m\) |
|---:|---:|---:|---:|
| 4 | 2 | 13; 224504 | 21; 104599 |
| 4 | 4 | 17; 337279 | 34; 157001 |
| 5 | 3 | 32; 173472 | 68; 79619 |
| 5 | 5 | 26; 553732 | 71; 260924 |
| 6 | 2 | 49; 59813 | 102; 26969 |
| 6 | 4 | 72; 562283 | 204; 263314 |
| 6 | 6 | 51; 840465 | 179; 394474 |

At each fixed height and deletion count, spreading vacancies over more parents **increased** the minimum gap. The closest case overall was at \(n=184\): among 96 bottom leaves numbered from 0, the rival deletes \(\{89,91,92,93,94,95\}\) instead of \(\{90,91,92,93,94,95\}\). It still loses by at least \(26969/10^6\). The proposed construction is ruled out throughout the tested family; the unrestricted conjecture remains unsettled by this computation.
