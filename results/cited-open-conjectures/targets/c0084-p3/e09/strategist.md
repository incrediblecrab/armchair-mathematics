[
  {
    "idea": "Test a three-way overlap in E₆. Let c be the trivalent node, A its three neighbors, u=s_c∏_{i∈A}s_i, w=w₀u, and J=S∖A. Use the three two-neighbor subsets of A as controls.",
    "why": "The condition u≤b is equivalent to s_c s_i≤b for every i∈A: in a fixed reduced word for b, take the earliest usable c, then the required leaves, which commute. Unlike the settled colength-two cases, one reflection can violate three ordered subword conditions simultaneously. Their overlap could lower the number of excluded reflections at a witness but not at any eligible neighbor.",
    "compute": "For x=w₀b≤w, set F_i(b)={r∈T : s_c s_i≰rb}. Order reversal gives exactly q_w(x)=1+|A|−|⋃F_i(b)|. One 51,840-by-36 reflection table covers all four tops. Propagate positive witnesses along Bruhat covers. At each decisive start, test every rb<b with u≤rb and no right descent in J, not just covers.",
    "progress_signal": "For the three-leaf top, seek union size 4 at b and every eligible rb, but at most 3 at some a∈[u,b]. That gives x=w₀b and witness z=w₀a. Record the individual F_i and their overlaps to distinguish a genuine three-way effect from one already present in a control."
  },
  {
    "idea": "Test the non-special vertex p=(1/2,0,0) in affine C₃. Take the fundamental alcove 1/2>x₁>x₂>x₃>0 and let J consist of the three walls containing p. Look for positive quotient neighbors that move the half-integral coordinate but fail to connect the maximal representatives.",
    "why": "A coset is identified by μ=gp, which has exactly one half-integral coordinate. An affine reflection r can take μ to a positive-defect coset ν without taking its maximal representative X_μ to X_ν. The coordinate that changes gives a concrete way to separate this obstruction from ordinary degree nonmonotonicity.",
    "compute": "Enumerate all full-support tops w=X_λ with ℓ(w)−5≤16. Obtain P_w={gp:g≤w} by subword recursion acting on p. The stabilizer has type A₁×C₂, so Lemma 6.1 gives d_w(X_μ)=5 plus the number of distinct other points of P_w reflected from μ. Compute maximal lifts in the 16-element fibers. Test X_μ≤X_ν by subwords, and test eligibility by the literal equality rX_μ=X_ν and increasing length.",
    "progress_signal": "Tabulate positive upward quotient neighbors by whether they move the half-integral coordinate and whether they connect maximal lifts. The target is a zero start with a positive neighbor in the move-but-fail category and none in either eligible category. Print X_μ, w, X_ν and the full eligible degree list."
  },
  {
    "idea": "Look for a parity obstruction in the right-angled pentagon: cyclically adjacent generators commute and all other pairs have Coxeter exponent ∞. Take J={s₀,s₁}.",
    "why": "This is crystallographic: use Cartan entries 0 for commuting pairs and −2 for the others. Its abelianization records five independent letter parities. Every reflection changes exactly one bit. Thus a positive witness can be certified invisible from x if every positive vertex of [x,w]∩M_J has parity distance other than one from x.",
    "compute": "Take w=max(cdW_J), where c and d independently range over products using each generator exactly once. Deduplicate and retain full-support tops; all have length at most 12. Build each full interval by subwords. Enumerate downward reflection edges by deleting each letter of a reduced word, retaining the endpoint even when the deletion is nonreduced. Use covers to propagate witnesses and all edges to compute degrees.",
    "progress_signal": "For every decisive x, count positive maximal representatives above it at parity distance one. Zero certifies the proposed obstruction; a nonzero count does not establish detection, so test those vertices for actual reflection adjacency. Report any failure with reduced words for x,w,z and degrees at x, z and every eligible upward neighbor."
  }
]
