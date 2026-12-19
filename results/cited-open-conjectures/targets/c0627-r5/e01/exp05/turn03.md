REPORT:

The three-layer hypothesis is **ruled out for every odd \(k=r\ge5\)**, including arbitrary mixtures of site types. Every sequence in the proposed family has length \(15r\) and contains a zero-sum subsequence of length \(8r\). This excludes the family as a source of counterexamples; it does not prove Conjecture 1.1.

The exact certificate uses a stronger restriction: partition the sites into \(p=(r-1)/2\) pairs and one singleton, and select exactly 16 terms per pair and 8 from the singleton. For each of the 1,120 site types, I enumerated all bounded triples \((x,y,z)\), recording their length, residue \(\delta=x-y+cz\bmod 8\), and tag \(v=y+hz\bmod 8\). A block’s signature records, for each common \(\delta\), its attainable tag sums. The enumeration gave 670 inclusion-minimal singleton signatures and 475 inclusion-minimal pair signatures across all 627,760 unordered site-type pairs.

I combined signatures by adding tag sets modulo 8 at each fixed \(\delta\). Keeping only inclusion-minimal signatures is exact for this test: enlarging a tag set cannot destroy a zero sum. For \(p=2,3,4,5,6,7,8\), the numbers of minimal combined signatures were respectively \(428,452,343,342,343,342,343\). At every step there were **zero incompatible combinations** with the 670 minimal singleton signatures: some common \(\delta\) always admitted opposite block and singleton tags. The entire signature set at \(p=8\) equaled that at \(p=4\), so the deterministic recurrence covers every \(p\ge2\).

Thus the selected terms have common residue at all sites, total tag zero, and length \(16p+8=8r\). They witness \(N_{8r}(S)>0\) under the paper’s indexed-subsequence definition.
