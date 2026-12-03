REPORT:

**No counterexample was found.** For every \(7\le n\le30\) and every \(D=G\setminus B\) that is a union of at most three cyclic intervals with \(3\le |D|\le n-4\), the exact maximum was \(2^{|D|}\), even allowing **all** \(n\) shifts. This covers 210,288 choices of \(D\) up to rotation and rules out the proposed star repairs and deletion patches throughout that range.

The upper certificate was a list of columns \(c_i\in\mathbb F_2^{|D|}\) such that the columns indexed by each \(D+t\) form a basis, verified by exact binary rank. Color \(S\) by \(\sum_{i\notin S}c_i\). If \(S,S'\) share a witness \(B+t\), then \(S\triangle S'\subseteq D+t\); equal colors force \(S=S'\) by independence. Thus a valid family has at most \(2^{|D|}\) members, and all supersets of one fixed translate attain the bound.

The direct Fano sweep tested 1,964,430 configurations for \(7\le n\le13\). None exceeded the bound; the best strictly subtarget ratio was \(11/16\). The seed gives a noncanonical **tie**: take \(n=7\), \(D=\{0,1,3\}\), and all eight sets missing at most one point. Any two members together miss at most two points, which fit in a translate of \(D\) because \(D-D=G\). No translate of \(B\) is common to all eight, but their density is exactly \(8/128=2^{-4}\).

An infinite restricted case was also ruled out: for \(n=7q\), any such three-interval shape, and witnesses chosen from \(\{jq,jq+1:0\le j<7\}\), the optimum is \(2^{|D|}\). At most six residue layers modulo \(q\) contain a transition of \(D\); separating the other layers reduced the check to 128 seven-point layer shapes and 38,077 core shapes on at most 42 points, all certified.

The broader asymmetric search was incomplete: on 63-point cores it left 35 of 325 one-exceptional-layer shapes and 168 of 918 two-exceptional-layer shapes with Fano bulk uncertified. Those are missing upper certificates, not oversized families. The selected-shift hypothesis looks unpromising; the unrestricted conjecture remains undecided by these computations.
