REPORT:
No counterexample. For all 210 choices of \(D\) formed from four nonzero cosets of \(\{1,5,25\}\) in \(\mathbb Z/31\), the unrestricted maximum is exactly **4096**, and only a star attains it. Thus the maximum density is \(4096/2^{31}=2^{-19}=2^{-|B|}\). This rules out the proposed phase trades, not counterexamples for arbitrary \(B\).

For the specified \(D\) and \(X=\{15,20,21\}\), only **70** distinct \(K\) had nonempty placement masks for all three pairs \(e\subset X\). Requiring pairwise intersection in even one coordinate gave an upper bound of **23**, versus the 1025 needed.

The unrestricted certificate uses the exact weight \(w(M)=|\{H:P(H)=M\}|\). I computed the weights for masks containing zero by enumerating all \(H\subseteq D\), then rotated them to obtain every nonempty mask. If a family has a singleton mask \(\{t\}\), every hole lies in \(D+t\), so its size is at most 4096. Otherwise, choose a family mask \(A\) of minimum cardinality. Every family mask meets \(A\) and has size at least \(|A|\), giving the upper bound
\[
\sum_{\substack{M\cap A\ne\varnothing\\ |M|\ge |A|}}w(M).
\]
The largest such bound over \(|A|\ge2\) was **708** for the starting \(D\), and **1946** across all 22 multiplier classes covering the 210 choices. No orbit restriction was imposed on family members.

The best possible net trade gain is therefore **zero**, even when losses are shared. For the starting \(D\), switching from the zero-star to the shift-one star realizes that tie: 132 outsider masks add 4064 holes and remove exactly 4064 distinct star holes.
