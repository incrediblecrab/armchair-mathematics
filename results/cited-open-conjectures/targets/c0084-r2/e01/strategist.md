[
  {
    "idea": "Search two to four steps below the longest element in finite E6, choosing the parabolic that excludes the most neighbors.",
    "why": "Table 1 gives near-longest tops with a degree increase, but that alone does not violate lookup. For fixed x,w, the strongest test is J = D_R(x) ∩ D_R(w), where D_R denotes right descents: every eligible J is a subset, and enlarging J can only remove witnesses.",
    "compute": "Write w=w0 v and x=w0 b. Enumerate v≤b with 2≤ℓ(v)≤4, b of full support, and ℓ(b)≤10. For v≤a≤b compute Q(a)=q_w(w0 a)=ℓ(v)−#{r∈T : ra<a and v≰ra}. This follows by order reversal; all downward reflection products ra are obtained by single-letter deletions from one reduced word for a. No interval near w0 needs to be materialized.",
    "progress_signal": "Return v,b,a,J with Q(a)>0 and Q(b)=0. Certify the neighbor condition by listing Q(c) for every deletion product c of b with v≤c and J∩D_R(c) empty: these are exactly the eligible upward neighbors after order reversal, and every listed value must be zero."
  },
  {
    "idea": "Test nonspherical affine Grassmannian tops in types C̃2 and G̃2 at the base representative x=w0(J), with J the finite nodes.",
    "why": "A reflection can reach a defective coset without landing at its maximal representative. At the base, the coset indexed by p has maximal representative m_p x, where m_p is its minimal representative, so it is an actual reflection neighbor exactly when m_p is a reflection. Nonspherical tops need not give equal defects in Weyl-conjugate directions.",
    "compute": "Enumerate minimal tops u of length ≤20 and set w=u x. Form P={g(0):g≤u} in the coroot lattice from subwords of u; retain P not invariant under the finite Weyl group. For each p∈P count the distinct p'∈P differing from p by a nonzero integer multiple of a coroot. By the affine reflection formula and Lemma 6.1, this count minus ℓ(u) is exactly q_w(m_p x).",
    "progress_signal": "Look for zero at 0 and at every nonzero p with m_p a reflection, but a positive value at another p. Output u, that p and its maximal lift, and the complete list of reflection-valued m_p with their counts. Testing all quotient neighbors instead would miss precisely this mechanism."
  },
  {
    "idea": "Test whether defect first appears beyond even the unrestricted reflection neighbors in the hyperbolic crystallographic triangle with m01=4, m12=6, m02=2.",
    "why": "Unlike the first two hypotheses, this needs no witness to be hidden by the parabolic. This rank-three group is outside the paper’s proved finite and affine-A cases; Proposition 3.3 allows a dihedral slice to contribute a degree increase on a later edge.",
    "compute": "Fix J={s1}. Enumerate full-support tops w of length ≤12 with right descent s1 using integer simple-root matrices. Build each I_w by subwords. Recover every graph edge by deleting each letter of one reduced word per vertex, keeping the product even when the remaining word is not reduced. Count both endpoints and form P={z:d_w(z)>ℓ(w)}.",
    "progress_signal": "In the Bruhat downward closure of P, seek an x with right descent s1 that is neither in P nor a downward reflection neighbor of any member of P. A certificate is a reduced-word triple x≤z≤w with z∈P, together with the degrees at x and every upward neighbor of x, all equal to ℓ(w). An empty search excludes only this bounded, stronger failure."
  }
]
