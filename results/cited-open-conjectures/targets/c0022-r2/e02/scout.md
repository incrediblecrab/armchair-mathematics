**No counterexample identified.** The Hermitian forms family can be ruled out for every proposed parameter: its score is strictly increasing with distance. For the other two searches, the classical literature gives useful filters and explicit positive controls, but I do not have an exhaustive result.

1. **Orbital graphs of \(\mathrm{PSL}(2,p)\).** Dickson’s subgroup classification restricts the proposed \(S_4\) cases to \(p=7,17,23\), and the \(A_5\) cases to \(p=11,19\). For unions of orbitals, use the suborbit multiplication method described in Brouwer, Cohen and Neumaier, *Distance-Regular Graphs* (1989): keep the individual stabilizer orbits until **after** forming the distance layers. Two orbits can belong to one layer without having the same neighbor counts into that layer.

   Biggs and Smith’s *On trivalent graphs* gives an exact \(p=17\) control. Its intersection array is \(\{3,2,2,2,1,1,1;1,1,1,1,1,1,3\}\). Put \(r=(1+\sqrt{17})/2=\theta_1\) and omit the common positive score factor \(1-r/3\). The cosine recurrence gives the four eligible scores, in order, as
   \[
   \frac{192}{13-r},\qquad \frac{300}{11+r},\qquad 27,\qquad \frac{196}{3+r}.
   \]
   Since \(2<r<3\), the first two are below \(27\) and the last is above it. The search should recover a strict maximum at \(7\).

2. **Binary cyclic-code quotients.** Delsarte’s *An Algebraic Approach to the Association Schemes of Coding Theory* (1973) supplies the useful dual-weight viewpoint. With zero and repeated generators excluded, let \(s\) be the number of distinct nonzero dual weights. Fourier diagonalization gives exactly \(s+1\) adjacency eigenvalues, so **\(s=d\) is necessary** for distance-regularity. Equality does not replace the layer-count test.

   An in-range control is \(n=15,\ g=1+x^5+x^{10}\). The five shifts \(x^jg\), \(0\le j<5\), generate repetition codes on disjoint triples. Each triple quotient is \(K_4\), so the graph is the Hamming graph \(H(5,4)\). A minimum dual word has two ones in one triple. In layer \(i\), that triple is active for a fraction \(i/5\) of vertices, and two of its three nonzero symbols are detected. Thus \(N_i/|L_i|=2i/15\), giving the paper’s normalized score **exactly \(i\)** and a strict maximum at \(5\).

3. **Hermitian forms graphs.** The decisive classical technique is self-duality of the Hermitian rank scheme, as treated in *Distance-Regular Graphs*. Write \(\lambda_j\) for the rank-\(j\) character eigenvalue in the question, so \(\theta_1=\lambda_2\). Averaging the trace character over matrix pairs of ranks \(i,2\) in either order gives
   \[
   u_i(\lambda_2)=u_2(\lambda_i)
   =\frac{\lambda_i^2-(q-2)\lambda_i-k}{k b_1}.
   \]
   Put \(x_i=(-q)^{-i}\) and \(h=q(q-1)/q^{2n}\). Substitution shows \(1-u_i(\lambda_2)\) is a positive constant independent of \(i\) times
   \[
   f_i=1-q^{-2i}-h(1-x_i).
   \]
   For \(1\le i<n\), we have \(h(1-x_i)\le q^{-2i}(1-q^{-1})(1+q^{-i})<q^{-2i}\). Hence \(f_i>1-2/4^i\ge i/(i+1)\). Since \(0<f_{i+1}\le1\),
   \[
   \frac{i^2}{f_i}<i(i+1)<(i+1)^2\le\frac{(i+1)^2}{f_{i+1}}.
   \]
   Thus even a **one-step** reversal is impossible. The maximum is always at \(d=n\); no parameter sweep is needed.
