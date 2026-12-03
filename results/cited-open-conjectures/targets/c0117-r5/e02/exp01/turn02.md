REPORT:

**No counterexample in the 30 specified cases.** The equal-width contribution \(T\) was negative in all 30, but the full coefficient \(D(m,n;2k)\) was strictly positive in every case. The loss never reached 29% of the net contribution \(D-T\) from the other splits.

The largest loss ratio \((-T)/(D-T)\) occurred at \((m,n,k)=(48,49,33)\), in degree \(66\). The exact coefficients were:

```text
[x^66] P_47 P_50 = 289888618922625903571426999904677470594544266536176540964062044410572385651
[x^66] P_48 P_49 = 283890846219117711363368943492146302232176280588503610774974984061664864891
               T = -2429590379399359713479272036106616417334116958224340787787402018099186339
             D-T = 8427363082907551921537328448637784779702102905897270976874462367006707099
               D = 5997772703508192208058056412531168362367985947672930189087060348907520760
```

For each required width \(w\), the computation summed squared hook-length dimensions over shapes \((w,\mu)\) with \(\mu\vdash s-w\) and \(\mu_1\le w\), then convolved over **all** width splits. No split was omitted: the two defects sum to \(m+n-2k\le44\).

The largest loss ratio at each successive \(m=48,51,54,57,60\) **decreased**: approximately 28.83%, 28.19%, 27.60%, 27.04%, and 26.53%. Thus the proposed negative term is real, but its domination is ruled out on this grid. The evidence favors Conjecture 1.3 without proving it.
