[
  {
    "idea": "Test unequal sizes at intermediate degrees, where some convolution terms already have the wrong sign.",
    "why": "At (m,n,d)=(3,4,4), the split 2+2 contributes 1·41−4·13=−11, although the full coefficient is 102−62=40. A counterexample requires the negative terms to outweigh the other splits.",
    "compute": "Generate rows through size 46 by Robinson–Schensted: sum f(λ)^2 over shapes with first row k, computing f(λ) by removing one corner at a time. For 18≤n≤45, ceil(n/2)≤m<n, and (m+n)/3≤d≤3(m+n)/4, sum every term P_{m−1,i}P_{n+1,d−i}−P_{m,i}P_{n,d−i}, treating out-of-range entries as zero.",
    "progress_signal": "Rank triples by the sum of absolute negative contributions divided by the sum of positive contributions. A ratio above one certifies failure; report the triple and the two exact integer sums."
  },
  {
    "idea": "Test low even degrees with nearly equal, much larger indices.",
    "why": "At fixed degree 2k and bounded gap n−m, Regev’s asymptotic makes the split k+k exponentially dominant in both products: i(2k−i) is uniquely maximized at i=k. Its leading exponential factors cancel in the comparison, so the sign depends on corrections that the leading asymptotic does not resolve.",
    "compute": "Use Bornemann’s exact table, converting probabilities to counts by multiplying row s by s!. Test d=2k for 2≤k≤10, 50≤n≤999, and n−m in {0,1,2,4,8}. Only columns 1 through 2k−1 enter either convolution. For d=4,6, the exact recurrences for u₁ through u₅ cited in §3.2 also permit a table-independent extension to n=4000.",
    "progress_signal": "Record the smallest exact ratio [x^d](P_{m−1}P_{n+1})/[x^d](P_mP_n) for each k. A ratio below one gives a witness; approaching one from above is expected and is not evidence of failure."
  },
  {
    "idea": "Search entire upper-tail families: fix the short size m and the deficit r=m+n−d, but leave n unbounded.",
    "why": "The top coefficient cancels, and deficit one gives exactly 2(n−m+1)>0. At larger fixed deficits the difference is a polynomial in n, so a sign change beyond any tabulated size can be tested exactly.",
    "compute": "For 2≤m≤30 and 2≤r≤12, set A_j(s)=P_{s,s−j}, zero outside the support. Form F(n)=Σ_{j=0}^r(A_j(m−1)A_{r−j}(n+1)−A_j(m)A_{r−j}(n)). Use hook lengths for the short rows. For n≥N=max(m,2r−1), Goulden’s formula in Bornemann’s footnote 24, multiplied by s!, expresses each long-row A_j(s) as a polynomial of degree at most 2j. Thus 2r+1 consecutive exact values from N determine F.",
    "progress_signal": "Nonnegative forward differences of every order at N certify F(n)≥0 on the whole integer ray. Otherwise isolate the real roots and test for an integer in each negative interval. Such an integer gives the certificate (m,n,m+n−r,F(n)); a negative interval containing no integer does not."
  }
]
