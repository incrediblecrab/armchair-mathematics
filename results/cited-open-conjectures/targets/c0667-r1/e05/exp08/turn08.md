REPORT:

**No counterexample occurs in the proposed family at any order \(35\le n\le60\).** The search covered all rooted heads of orders 5–10, all positive handle splits, all interior tuning sites, and every \(t=0,\ldots,\lfloor b/2\rfloor\) for \(b=2,\ldots,5\). Exact finite-radius resonance does occur, but it does not produce a competitive joined gap.

**Closest result.** At \(n=35\), start with \(P_{21}\) and attach five leaves and one two-edge pendant path to each endpoint. Call this tree \(T\). Against the unique winning comet \(C(7,21)\), the exact enclosures are
\[
\begin{aligned}
2^{96}g(T)&\in[10239044566060379756043,\;10239044566060379756046],\\
2^{96}G_{35}&\in[2600321235348584637532,\;2600321235348584637534].
\end{aligned}
\]
Thus \(3.937607<g(T)/G_{35}<3.937608\), the smallest non-comet ratio in the search. At every tested order, a least-gap eligible non-comet had this same shape: one two-edge arm at each hub, with 5 leaves per hub for \(n=35\)–37, 6 for 38–44, and 7 for 45–60. By \(n=60\), its ratio was between \(11.368958\) and \(11.368959\).

**An exact unequal-limb resonance.** Build the strong head at \(u\) by giving it a two-edge pendant path and a neighbor bearing six leaves. Append an eight-edge handle at \(u\). For the weak head, take \(v_0v_1v_2v_3v_4\), put one leaf at \(v_0\) and two at \(v_4\), and append a four-edge handle at \(v_0\). Tune by adding five leaves at \(v_2\) (\(b=5,t=0\)). The resulting limbs have orders 18 and 17. Their common squared Perron radius is the largest root of the exact common factor
\[
y^5-16y^4+88y^3-206y^2+190y-37.
\]
Extending both handles by one edge breaks the equality. Joining the original tips gives \(2^{96}g\in[955476341000445045020460,955476341000445045020463]\), **more than \(367G_{35}\)**. At order 35 alone, 14 screened parameter choices also had a strictly smaller joined gap at an integer \(t\) other than the one minimizing limb-radius detuning.

**Certificate method.** Recutting the bridge covered all handle splits without assuming the joining edge was nodal. For surviving pairs, I used the exact joined characteristic polynomial \(P_A P_J-P_{A-a}P_{J-j}\), where \(a,j\) are the tips. Integer sign-variation counts isolated its two largest positive adjacency roots after squaring; the same calculation compared every same-order comet. The unique winning comet parameters were \(k=7,8,9,10\) on orders 35–41, 42–49, 50–57, and 58–60, respectively. This rules out the tuning hypothesis on the tested range, not a counterexample elsewhere.
