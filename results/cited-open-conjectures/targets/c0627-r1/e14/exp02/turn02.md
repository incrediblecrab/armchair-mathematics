REPORT:

**No counterexample occurs in the one-split family.** For every \(d=3^m\ge27\), set \(q=3d\) and use the specified caps and shift. The sequence has the conjectured threshold length \(8q-4\). On the plain grid points, select the multiplicities
\[
\begin{pmatrix}
2d-1&2d&2d+1\\
2d&1&d-1\\
2d+1&d-1&0
\end{pmatrix}
\]
and take no shifted term. Every entry fits its cap. Both the row and column margins are \((2q,q,q)\), so the selection has length \(4q\) and integer coordinate sum \((q,q,q,q)\), hence sum zero in \(C_q^4\). This profile alone contributes exactly
\[
(2d-1)\binom{3d-1}{d-1}^{4}\binom{3d-1}{d-2}^{2}>0
\]
indexed subsequences.

At \(d=27\), I also computed the **full indexed count** by tabulating each row by its selected size and two column residues, then combining rows of total size \(324\) with cancelling residues:
```text
N_324 = 3476638496914871382229068232933039267670298141697971881466084721535060262321963961126233433571038283952296500769913059770080010187238131885100468420723258776264691296
```

The restricted obstruction is real. At each \(d=27,81,243,729\), exactly 25 profiles with all cell totals divisible by \(d\) passed the length and row tests. Seven passed the first column-coordinate test, and **none** of their 35 split allocations passed the last coordinate. In general the divided row totals are forced to be \((3,3,6)\), forcing \(2d\) terms at cell \(22\). The shifted lift must supply \(d+s\) with \(a\le s\le a+4\); cancellation requires \(d/3\mid s\). The interval misses \((d/3)\mathbb Z\) by \((d/3-5)/2\), giving gaps \(2,11,38,119\) in the four runs. That gap grows, but the explicit unrestricted witness avoids cell \(22\) entirely. This rules out the family, not the conjecture.
