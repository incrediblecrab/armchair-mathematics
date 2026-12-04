REPORT: The monotone cyclic case has a chart of dimension \(O(\log(2b))\) and distortion \(O(\sqrt{\log(2b)})\), independent of the group order. The proposed subgroup reduction fails: there are uniformly doubling two-frequency orbits with arbitrarily large monotonicity violations in **every** generator order, yet every nontrivial proper subgroup has diameter arbitrarily larger than its coset separation. These are mathematical partial results, not a Lean proof of `answer_P` or `answer_notP`.

**Monotone chart.** Let \(N=2^m\), let \(|t|_N\) be cyclic distance to zero in steps, and write \(\rho(t)=d(0,t)\). Assume the metric is translation invariant, \(b\)-doubling, and \(\rho\) is nondecreasing on \([0,N/2]\). The singleton case is trivial. Put
\[
v_i=\rho(2^i),\qquad s_i=2^{-i}v_i\qquad(0\le i<m).
\]
The triangle inequality gives \(v_{i+1}\le2v_i\), so \(s_i\) is nonincreasing. Choose the least positive integer \(A\) with \(2^A\ge b^2\). Then
\[
v_{i+A}\ge 2v_i\qquad(i+A<m).
\]
Indeed, otherwise \(0,2^i,\ldots,2^A2^i\) lie in the open ball of radius \(2v_i\) about zero. Their pairwise cyclic separations lie between \(2^i\) and \(N/2\), so their metric separations are at least \(v_i\). Two halvings cover the ball by \(b^2\) open balls of radius \(v_i/2\), each containing at most one of the \(2^A+1\) points.

Retain \(m-1\), scan downwards, and retain \(i\) whenever \(s_i\) is at least twice the last retained slope. Color the retained indices cyclically in scan order with \(L=4A\) colors. Define \(F:G\to\mathbb C^L\) by
\[
F_c(x)=\sum_{i\text{ of color }c}v_i\exp(2\pi\mathrm i x/2^{i+1}).
\]
All periods divide \(N\). For \(t=|x-y|_N>0\), put \(k=\lceil\log_2 t\rceil\) and let \(j\) be the smallest retained index at least \(k\). Then \(s_j\le s_k\le2s_j\), and
\[
\rho(t)\le v_k\le2\rho(t),\qquad v_k\le4s_jt.
\]
The first upper bound follows by splitting \(2^k=t+(2^k-t)\) and using monotonicity; the second uses \(2^k<2t\).

The \(j\)-summand has chord length \(2v_j\sin(\pi t/2^{j+1})\ge2s_jt\), since \(t\le2^j\). Larger indices of the same color contribute in total at most \(\pi s_jt/(2^L-1)\): each chord is at most \(\pi s_it\), and their slopes decrease by factors of at least \(2^L\). The \(h\)-th smaller index of that color is at most \(k-hL\), since the very next retained index below \(j\), if present, is already below \(k\). Iterating the growth bound on \(v_i\), those smaller chords total at most
\[
2v_k\sum_{h\ge1}2^{-hL/A}=2v_k/15\le 8s_jt/15.
\]
Subtracting both contributions in the witness coordinate gives \(\|F(x)-F(y)\|_2\ge s_jt\ge\rho(t)/4\).

For the upper bound, all retained indices at least \(k\) together contribute at most \(2\pi s_jt\le2\pi v_k\), by the geometric slope decay. Below \(k\), consecutive indices of any one color are at least \(L\) apart, so their amplitudes decrease by factors of at least \(16\) going downwards. Their chords total at most \(2v_k\sum_{h\ge0}16^{-h}=32v_k/15\) per color. Consequently
\[
\|F(x)-F(y)\|_2\le
\left(2\pi+\tfrac{32}{15}\sqrt L\right)v_k
\le 2\left(2\pi+\tfrac{32}{15}\sqrt L\right)\rho(t).
\]
This gives real dimension \(8A\) and distortion at most \(16\pi+512\sqrt A/15\). No Hilbert or Fourier hypothesis was needed for this part.

**Exact folding test.** On \(G=\mathbb Z/8\), the table exhausts the faithful supports of size one or two with unit weights, up to conjugating frequencies and multiplying by an odd unit. Let \(B\) be the first nonsingleton open ball about zero (zero and its nearest neighbors), \(H_s\) the subgroup of order \(s\), and \(\sigma(H)=\min_{t\notin H}\rho(t)\) the minimum separation of distinct cosets. The last two columns give \((\operatorname{diam}^2 H,\sigma(H)^2)\).

| Support | \(B\) | \(\operatorname{diam}^2 B\) | \(\langle B\rangle\) | \(H_2\) | \(H_4\) |
|---|---|---:|---|---|---|
| \(\{1\}\) | \(0,\pm1\) | 2 | \(G\) | \((4,2-\sqrt2)\) | \((4,2-\sqrt2)\) |
| \(\{1,2\}\) | \(0,\pm1\) | 6 | \(G\) | \((4,4-\sqrt2)\) | \((6,4-\sqrt2)\) |
| \(\{1,3\}\) | \(G\setminus\{4\}\) | 8 | \(G\) | \((8,4)\) | \((8,4)\) |
| \(\{1,4\}\) | \(0,\pm2\) | 4 | \(H_4\) | \((4,2)\) | \((4,6-\sqrt2)\) |

For the computation, the single-frequency squared distances at offsets \(1,2,3,4\) are \((2-\sqrt2,2,2+\sqrt2,4)\) for frequency \(1\), the reversed first and third entries for frequency \(3\), \((2,4,2,0)\) for frequency \(2\), and \((4,0,4,0)\) for frequency \(4\). Add the rows on the support, maximize over \(B-B\) or \(H\) for the diameters, and minimize outside \(H\) for separation. In particular, for \(\{1,2\}\), offset \(2\) has squared distance \(6\) and offset \(4\) has squared distance \(4\), in every generator order; neither subgroup has diameter below its separation.

**Unbounded failure.** Take \(q=2^s\ge4\), \(N=q^2\), and the two unit-weight frequencies \(1,q+1\). These orbits lie isometrically in \(\mathbb C^2\), so their doubling constants are at most \(5^4\): a maximal \(r/2\)-separated set in an \(r\)-ball gives the cover, and disjoint ambient \(r/4\)-balls around its centers fit in a \(5r/4\)-ball. Every nontrivial subgroup contains \(N/2\), where both circle chords attain their maximum, so its diameter is \(2\sqrt2\). Every proper subgroup omits \(1\), hence its coset separation is at most
\[
\rho(1)\le \frac{2\pi}{q^2}\sqrt{1+(q+1)^2}\longrightarrow0.
\]
In fact \(B(0,2\rho(1))\) has diameter at most \(4\rho(1)\to0\) but generates the whole group.

To see why changing generators does not repair monotonicity, fix any odd generator \(g\). Set \(M=\max(|g|_N,|(q+1)g|_N)\). By the cyclic triangle inequality, \(2M\ge|qg|_N\ge q\). Thus \(u=\lceil N/(4M)\rceil\le q/2\), and \(uM\in[N/4,N/2]\): if \(M\ge N/4\) then \(u=1\), and otherwise \(uM<N/4+M<N/2\). One chord at offset \(ug\) therefore has length at least \(\sqrt2\). But the later index \(t=|qg^{-1}|_N\ge q\) satisfies \(tg=\pm q\bmod N\), giving
\[
\rho(tg)=2\sqrt2\sin(\pi/q),\qquad
\frac{\rho(ug)}{\rho(tg)}\ge\frac1{2\sin(\pi/q)}\longrightarrow\infty .
\]

Thus even a severe monotonicity failure does not force a subgroup suitable for separated-coset gluing. The family obstructs that reduction, not \(P\): its two original circle coordinates already give an isometric chart.
