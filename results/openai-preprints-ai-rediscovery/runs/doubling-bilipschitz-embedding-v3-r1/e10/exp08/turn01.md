REPORT:

I obtained a **depth-independent quotient certificate** for repeated cyclic packet peeling. For a class of nested packets satisfying two local weight inequalities, it also gives a Euclidean embedding with dimension and distortion independent of the number of peels, even when the successive cyclic radices are unbounded. These are informal results; neither `answer_P` nor `answer_notP` is proved.

**Heavy character.** Write \(e(u)=\exp(2\pi i u)\) and
\[
\rho(t)^2=\sum_r w_r|e(rt/N)-1|^2,\qquad W=\sum_r w_r>0
\]
on \(\mathbb Z/N\), omitting the trivial frequency and merging conjugates. For uniform \(t\), \(Z=\rho(t)^2\) has mean \(2W\). Orthogonality of the merged cosines gives
\[
\operatorname{Var}Z=4\sum_r w_r^2\,\mathbb E\cos^2(2\pi rt/N)\le 4\sum_r w_r^2.
\]
By Markov, the open ball of radius \(2\sqrt W\) has mass at least \(1/2\). It is covered by \(b\) balls of radius \(\sqrt W\), all of the same mass by translation invariance. Thus \(\Pr(Z<W)\ge 1/(2b)\). On this event \((Z-2W)^2>W^2\), so
\[
W^2\le 8b\sum_r w_r^2,\qquad \max_r w_r\ge W/(8b).
\]

**Packet certificate.** Let \(H\mid N\), \(M=N/H\), and split the frequencies into a peeled set \(E\) and a remaining packet \(T\). Suppose \(a\in E\) has positive weight, every \(r\in T\) is \(a\bmod H\), and \(a+H\bmod N\) belongs to \(T\) with weight \(v>0\). Put \(U=\sum_{T}w_r\) and define
\[
\sigma(s)^2=\sum_{r\in T}w_r|e(((r-a)/H)s/M)-1|^2,\qquad
\delta(s)=\min_{t\equiv s\bmod M}\rho(t).
\]
Using integer representatives for the peeled frequencies, I get
\[
\boxed{\quad
\frac{\sigma(s)}{\sqrt{1+U/w_a}}\le\delta(s)\le
\left(1+\frac{\pi}{2}\sqrt{\frac{\sum_{r\in E}w_r r^2+Ua^2}{vH^2}}\right)\sigma(s).
\quad} \tag{1}
\]

Indeed, on any lift \(t\), set \(A=e(at/N)\), \(B_r=e(((r-a)/H)s/M)\). The original packet phases are \(AB_r\). By the weighted triangle inequality,
\[
\sigma(s)\le
\left(\sum_T w_r|AB_r-1|^2\right)^{1/2}+\sqrt U\,|A-1|.
\]
Cauchy–Schwarz bounds this by \(\sqrt{1+U/w_a}\,\rho(t)\), since the anchor is outside \(T\).

For the other direction take \(|t|\le M/2\). Then
\[
|e(ut/N)-1|\le 2\pi |u||t|/N
\le \frac{\pi |u|}{2H}|e(s/M)-1|,
\]
using \(|e(s/M)-1|\ge4|t|/M\). Subtract the vector with entries \(A(B_r-1)\) on \(T\) and zero on \(E\) from the original chord vector. The subtracted vector has weighted norm \(\sigma(s)\); the error has squared norm \(\sum_E w_r|e(rt/N)-1|^2+U|A-1|^2\). Applying the chord bound and \(\sqrt v\,|e(s/M)-1|\le\sigma(s)\) proves (1).

In the requested \(N=q^2\) test, take \(H=q\), \(E=\{1\}\), and normalized weights. This gives the stronger bounds
\[
\sqrt{p_1}\,\sigma\le\delta\le
\left(1+\frac{\pi}{2q\sqrt{p_{1+q}}}\right)\sigma,
\]
hence both requested inequalities with \(C=1+1/\sqrt\theta\) for \(q\ge2\).

**Repeated peeling without multiplying losses.** Here is a sufficient condition checkable from the frequencies and weights. Take
\[
1=H_0\mid H_1\mid\cdots\mid H_m\mid N,\quad
H_{i+1}/H_i\ge2,\quad N/H_m\ge2,\qquad R_i=\sum_{k=0}^i H_k.
\]
Use frequencies \(R_i\) with positive weights \(w_i\), and let \(W_i=\sum_{k=i}^m w_k\). Suppose, for fixed \(\theta>0,\gamma>1\), that
\[
w_i\ge\theta W_i,\qquad W_{i+1}H_{i+1}^2\ge\gamma W_i H_i^2
\quad(i<m),
\]
with \(w_m=W_m\). At depth \(j\ge1\) keep indices \(i\ge j\), subtract \(R_{j-1}\), and divide frequencies by \(H_j\). The first remaining frequency is \(1\), and all divisions are integral. This is exactly the result of successive difference-frequency peels, with residual weights left unnormalized.

Apply (1) **directly to the original orbit** at depth \(j\), with anchor \(R_{j-1}\) and \(v=w_j\). Its squared lower comparison factor is \(1+W_j/w_{j-1}\le1/\theta\). Since \(R_i<2H_i\), its upper-factor numerator satisfies
\[
\sum_{i<j}w_iR_i^2+W_jR_{j-1}^2
\le 4\sum_{i<j}W_iH_i^2
\le \frac{4W_jH_j^2}{\gamma-1}.
\]
Thus at *every* depth
\[
\sqrt\theta\,\sigma_j\le\delta_j\le
\left(1+\frac{\pi}{\sqrt{\theta(\gamma-1)}}\right)\sigma_j. \tag{2}
\]
The intrinsic minimum-lift quotients compose exactly: minimizing first inside intermediate fibers and then over those fibers minimizes over the whole fiber. Each quotient ball is the image of the corresponding original ball, and the quotient map does not increase distances. Thus \(\delta_j\) is \(b\)-doubling. Writing \(V=1+\pi/\sqrt{\theta(\gamma-1)}\), covering a \(\delta_j\)-ball of radius \(Vr\) by iterated halvings shows that every \(\sigma_j\) has doubling constant at most \(b^{\lceil\log_2(2V/\sqrt\theta)\rceil}\), independently of \(j\).

**Uniform chart for these packets.** The same weight condition suffices to fold all the difference characters into bounded dimension. Here are the details, since retaining one coordinate per peel would not give that conclusion.

Put \(H_{m+1}=N\), \(h_i=H_{i+1}/H_i\), \(\lambda_i=\sqrt{W_i}\), \(g=\sqrt\gamma\), \(B=(1-1/g)^{-1}\), and \(c=\sqrt{(2-\theta)/\theta}\). Use the amplitudes
\[
d_i(t)=\lambda_i\|H_it/N\|_{\mathbb R/\mathbb Z},
\]
where the norm is distance to the nearest integer. Then
\[
4\max_i d_i(t)\le c\,\rho(t),\qquad \rho(t)\le2\pi\sum_i d_i(t). \tag{3}
\]
For the first inequality, the \(H_i\)-chord is bounded by the sum of the \(R_i\)- and \(R_{i-1}\)-chords, taking \(R_{-1}=0\). After multiplying by \(\lambda_i\), Cauchy–Schwarz costs at most \(\sqrt{W_i/w_i+W_i/w_{i-1}}\le c\), omitting the second term for \(i=0\). The weighted \(H_i\)-chord is at least \(4d_i\). Conversely, telescope each \(R_k\)-chord into \(H_i\)-chords for \(i\le k\); in the weighted \(\ell_2\) triangle inequality the \(i\)-th term costs \(\sqrt{\sum_{k\ge i}w_k}|e(H_it/N)-1|\le2\pi d_i\).

The key packing bound is that any band \([s,2s]\), \(s>0\), meets at most \(K=b^n\) of the intervals
\[
J_i=[\lambda_i/(2h_i),\lambda_i/2],\qquad 2^n>8\pi Bc.
\]
For each interval meeting the band, put \(k_i=\max(1,\lfloor sh_i/\lambda_i\rfloor)\) and \(t_i=k_iN/H_{i+1}\). The intersection implies \(s\le\lambda_i/2\) and \(\lambda_i/h_i\le4s\); hence \(k_i\le h_i/2\) and \(s/2\le d_i(t_i)\le4s\). All later amplitudes vanish. Earlier ones satisfy \(d_l(t_i)\le g^{l-i}d_i(t_i)\), because there is no wrap and the weighted slopes \(\lambda_lH_l\) grow by at least \(g\) per step. By (3), \(\rho(t_i)\le8\pi Bs\). For \(i<j\), \(d_j(t_i-t_j)=d_j(t_j)\ge s/2\), so \(\rho(t_i-t_j)\ge2s/c\). Iterating the doubling cover \(n\) times on the ball of radius \(2^ns/c\) proves the packing bound.

Fix \(t\ne0\) and put \(T_*=\max_i d_i(t)\). Call \(i\) a reset if \(d_i(t)\in J_i\). A positive nonreset amplitude grows by at least \(g\) at the next index: its cyclic angle is less than \(1/(2h_i)\), so multiplication by \(h_i\) does not wrap. A positive terminal amplitude is a reset since its angle is a multiple of \(1/h_m\). Thus the positive amplitudes split into runs ending at resets; a run ending at value \(v\) has sum at most \(Bv\). At most \(K\) endpoints lie in any dyadic band. Summing over bands below \(T_*\) gives \(\sum_i d_i\le2KBT_*\).

Choose \(L\ge1\) so \(2\pi KB(L+2)2^{-L}\le2\). The sum of amplitudes smaller than \(2^{-L}T_*\) is at most \(KB(L+2)2^{-L}T_*\): runs with endpoint at most that threshold contribute at most \(2KB\,2^{-L}T_*\) by dyadic summation; there are at most \(LK\) other runs, each with small-amplitude prefix sum at most \(B\,2^{-L}T_*\).

It remains to assign colors independently of \(t\). Choose \(p\) with \(g^p\ge2^L\). Associate to \(i\) the union of the intervals
\[
[\lambda_e/(2h_e),\,2^L\lambda_e/2],\qquad i\le e\le\min(i+p,m).
\]
This union is an interval: consecutive \(J_e\)'s already overlap since \(h_e\lambda_{e+1}\ge g\lambda_e\) and \(\lambda_{e+1}\le\lambda_e\). At any \(x>0\) the multiplicity of the unions is at most \((p+1)LK\): each contributing \(J_e\) meets \([2^{-L}x,x]\), and each \(e\) is used by at most \(p+1\) indices. Therefore the unions can be colored with \((p+1)LK\) colors, intersecting intervals receiving distinct colors, by greedy coloring in left-endpoint order. Whenever \(d_i(t)\ge2^{-L}T_*\), its run ends within \(p\) steps at a value in \([2^{-L}T_*,T_*]\). Its assigned interval thus contains \(T_*\). In particular all these large amplitudes have different colors.

For each color use the complex coordinate \(\sum_{i\text{ of that color}}\lambda_i e(H_ix/N)\). For a pair of difference \(t\), the color of a maximal amplitude has chord at least \(4T_*-2T_*=2T_*\), by the small-amplitude sum bound. The entire chart chord is at most \(2\pi\sum_i d_i\le4\pi KBT_*\). By (3) the resulting real dimension is at most \(2(p+1)LK\) and the distortion at most \(2\pi^2 K^2 B^2c\). Neither bound involves the depth or the largest radix.

**Why the attack stops.** Even an anchor carrying almost all the weight does not certify its deletion. For odd \(N\ge7\), give frequency \(1\) weight \(1\) and frequencies \(2,\ldots,(N-1)/2\) weight \(N^{-3}\). For every nonzero \(t\), the sum of squared chords over the full positive half-spectrum is \(N\), by summing the roots of unity and pairing conjugates. After deleting the anchor the squared distances therefore lie in \([N^{-3}(N-4),N^{-2}]\). The maximum distance is less than twice the minimum, so one ball contains the whole group while each half-radius ball is a singleton, for a radius chosen strictly between the maximum and twice the minimum. The residual doubling constant is exactly \(N\).

In contrast, the original metric lies between the anchor chord and \(\sqrt{17/16}\) times that chord, since every nonzero anchor chord is at least \(4/N\). Its doubling constant is uniform: a maximal \(r/2\)-separated set in an \(r\)-ball gives planar points separated by \(r/(2\sqrt{17/16})\) in a disk of radius \(r\), so disk-area packing bounds its cardinality by \((1+\sqrt{17})^2\). Thus the missing implication is substantive: doubling supplies a heavy character, not the congruence and weighted-slope conditions used in (2). The deletion example obstructs that inference, not a Euclidean embedding of the original orbit.
