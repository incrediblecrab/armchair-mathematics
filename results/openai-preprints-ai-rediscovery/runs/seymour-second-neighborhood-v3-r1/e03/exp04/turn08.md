REPORT:

Neither `answer_P` nor `answer_notP` was proved. **Lean did prove that every blow-up of an oriented two-layer translation template over `ZMod p`, for every prime `p`, has a good vertex.** Clone counts may vary from vertex to vertex, even within a layer. For three layers, exact integer computation found a lifted dual for every template at \(p=3,5,7\); those enumerations were not kernel-verified.

**Lean result.** The full proof, including `column_layer`, `good_of_qdual`, and `two_dual`, is the turn-5 block, which compiled with no `sorry`. Its final theorem was:

```lean
theorem two_orbit_blowups {p : ℕ} [Fact p.Prime] (A : Off Bool p) (h : IsOriented (rel A))
    {W : Type} [Fintype W] (π : W → Bool × ZMod p) (hπ : Function.Surjective π) :
    ∃ a : W, (firstNeighbors (fun u v => rel A (π u) (π v)) a).card ≤
      (secondNeighbors (fun u v => rel A (π u) (π v)) a).card := by
  obtain ⟨y, hy, hp, hd⟩ := two_dual A h
  exact good_of_qdual A h π hπ y hy hp hd
```

Here \(A_{ij}\) is the set of offsets for arcs from layer \(i\) to layer \(j\). Put
\[
B_{ij}=A_{ij}\cup\bigcup_k(A_{ik}+A_{kj}),\qquad
Q_{ij}=2|A_{ij}|-|B_{ij}|.
\]
The exact second-neighbor offsets are \(B_{ij}\setminus A_{ij}\): on the diagonal, a two-step return to the starting vertex is impossible by asymmetry. For each fixed target in layer \(j\), subtracting the source coordinate from its coordinate is a bijection on offsets. Thus the sum of its signed-neighbor entries over sources in layer \(i\) is exactly \(Q_{ij}\). This is `column_layer`. Consequently any nonzero integer \(\lambda\ge0\) with \(\lambda^TQ\le0\) lifts, by assigning \(\lambda_i\) to every vertex of layer \(i\), to the certificate required by `good_of_blowup_dual`.

The two-layer certificate is explicit. Write \(s_i=|A_{ii}|\), \(s_j=|A_{jj}|\), \(m=\max(s_i,s_j)\), \(x=|A_{ij}|\), and \(y=|A_{ji}|\). Asymmetry gives \(x+y\le p\); looplessness and asymmetry give \(2s_i+1\le p\). For \(T_i=\{0\}\cup A_{ii}\), Cauchy–Davenport gives \(|T_i+T_i|\ge2s_i+1\). Since \(T_i+T_i\subseteq\{0\}\cup B_{ii}\), this proves \(Q_{ii}\le0\). If \(x>0\), then \(B_{ij}\) contains both \(T_i+A_{ij}\) and \(A_{ij}+T_j\), so \(|B_{ij}|\ge\min(p,x+m)\).

- If \(x=\min(x,y)\le m\), then \(2x\le p\) and \(2x\le x+m\). Hence \(Q_{ij}\le0\), also trivially when \(x=0\). Row \(i\) is entrywise nonpositive, so its unit vector is a dual. The other ordering is symmetric.
- If \(x,y>m\), both diagonal balls contain the cross-return sumset, of size at least \(x+y-1\). Thus both diagonals are at most \(2m+1-x-y\). The cross bounds give \(Q_{ij}\le x-m\) and \(Q_{ji}\le y-m\), since \(x+m,y+m\le p\). The column sums are therefore at most \(m+1-x\) and \(m+1-y\), both nonpositive. Take \(\lambda=(1,1)\).

**Three-layer computation.** Delete layer \(k\), take the two-layer certificate above, and extend it by zero to a row \(L_k\). In a small-cross tie, use the sum of the two valid unit certificates. Restoring layer \(k\) can only enlarge the balls between retained layers, so \(D=LQ\) is nonpositive off its diagonal. A nonzero \(c\ge0\) with \(c^TD\le0\) gives the full dual \(c^TL\), which is nonzero because every row of \(L\) is nonnegative and nonzero.

At \(p=3\), direct offset-union enumeration of all \(3^{12}=531{,}441\) labelled assignments found **512,199** where one lifted row sufficed and **19,242** where no single lifted row sufficed but a mixture did. For example, putting only offset-zero arcs around the layer cycle \(0\to1\to2\to0\) gives
\[
Q=\begin{pmatrix}0&1&-1\\-1&0&1\\1&-1&0\end{pmatrix}.
\]
The lifted rows are the three unit vectors: each fails alone, and their sum gives zero in every column.

The larger enumeration used cardinality bounds first and exact offset unions where necessary. Entries below count **labelled assignments**, classified by the first stage that certified them, not by minimum support of the exact dual.

| \(p\) | Total | Single row by degree bounds | Additional mixtures by degree bounds | Additional by shift-independent offset bounds | Remaining certified by exact unions |
|---:|---:|---:|---:|---:|---:|
| 3 | 531,441 | 508,815 | 21,114 | 0 | 1,512 |
| 5 | 10,460,353,203 | 10,083,108,195 | 367,793,008 | 9,299,500 | 152,500 |
| 7 | 205,891,132,094,649 | 197,873,608,245,169 | 7,888,194,321,992 | 129,324,403,068 | 5,124,420 |

The total is \(3^{3(p-1)/2+3p}\): each internal opposite-offset pair and each cross-layer offset pair independently has three orientations, counting absence. After the degree tests and layer permutations, respectively 4, 23, and 75 residual degree patterns remained. Layer translations normalize offsets independently on two cross pairs forming a forest. When all three pairs are nonconstant, one relative shift remains. The shift-independent test bounded an off-diagonal union below by the larger of its direct/end-layer contribution and its third-layer contribution; the final test took the actual union for each remaining shift.

The mixture tests used integer arithmetic. For a \(3\times3\) matrix \(D\) nonpositive off-diagonal, a nonpositive diagonal entry gives a single-row certificate. With positive diagonal, a mixture exists exactly when \(\det D\le0\). Indeed, a nonpositive principal two-by-two minor gives a two-row certificate by cancelling one column, and expansion along the complementary diagonal gives \(\det D\le0\). Otherwise all principal two-by-two minors are positive, so \(\operatorname{adj}(D)\) is nonnegative with positive diagonal. If \(\det D\le0\), any adjugate row certifies; if \(\det D>0\), the inverse is nonnegative, ruling out a certificate.

**What failed:** the separate sumset-size bounds do not always certify a mixture. In the six-singleton regression case over `ZMod 3`, every cross set is \(\{1\}\) and every internal set is empty. The direct cross offset is \(1\), whereas the path through the third layer has offset \(2\). Taking only the maximum of their sizes misses their disjointness and gives the lifted upper-bound matrix \(2I_3\), which has no mixture. Taking the actual unions gives \(Q=-I_3\).

No exact case tested required an unrestricted dual or admitted a positive weighted-gap witness. The lifted-mixture line remains promising for three prime orbits, but the missing step is a union bound or structural argument valid for arbitrary primes. Even that would establish a family result, not the unrestricted proposition `P`.
