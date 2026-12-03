REPORT:
No counterexample was found. For **all 9,591 odd primes \(p\le100{,}000\)**, exact evaluation found a quadratic nonresidue surviving every row through \(m=(p-1)/2\). The character test is useful for ruling out coverage by the critical prefix, but it does not prove Conjecture 1.7 for all primes.

At \(R=\min(m,\lceil2\sqrt m\rceil)\), the bound \(H_R\ge L=m-\lfloor R^2/4\rfloor+J\) was positive for **9,330** primes, zero for 32, and negative for 229. In **all 99 cases with \(D=m\)**, \(J>0\): none achieved perfect coverage. Even at \(p=44{,}111\), where the bound was weakest (\(L=-25\)), direct evaluation left **21,907 of 22,055** nonresidues unhit by the prefix.

An exact certificate for the largest tested \(D=m\) case is **\(p=99{,}013\), \(c=6\)**. Here \(R=445\), \(D=m=49{,}506\), and \(J=227\); the actual prefix survivor count was \(49{,}281\). For the **full** range,
\[
6^{49{,}506}\equiv-1,\qquad
\prod_{r=0}^{49{,}506}Q_r(6)\equiv88{,}214\pmod{99{,}013}.
\]
These residues are reproducible from \(Q_0(c)=Q_1(c)=1\) and
\[
rQ_r(c)=(2r-1)c^{[r\ \mathrm{even}]}Q_{r-1}(c)-(r-1)Q_{r-2}(c).
\]

The sign counts also support the proposed trend: for \(10{,}000<p\le100{,}000\), there were \(1{,}271{,}739\) sign changes and \(1{,}319{,}108\) negative signs across \(2{,}648{,}931\) row transitions. The evidence favors the conjecture and shows why degree alone overestimates what the critical prefix can cover.
