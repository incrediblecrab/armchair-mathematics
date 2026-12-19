[
  {
    "idea": "Test whether two parabolic Bruhat bounds veto each other’s replacement labels in E₇. Use the chain 1–3–4–5–6–7 with 2 attached to 4, and J=S−{1,2}.",
    "why": "A right coset is determined by the flag P=(uω₁,uω₂), and Bruhat comparison is equivalent to passing both maximal-parabolic projection tests. An eligible product allowed by one bound can fail the other. Unlike a search near w₀, this tests the interaction at every top of a 4,032-element quotient.",
    "compute": "Enumerate the 4,032 flags, their maxima m(P), and the actions of all 63 reflections. For w=m(Q) and P≤Q, count N=#{t:tP≠P and tP≤Q}. Since W_J has type A₅, Lemma 6.1 gives d_w(m(P))=15+N. An upward image P′=tP is eligible only if t m(P)=m(P′). Precompute both projection-order tables and scan all comparable pairs, recomputing defects under the joint bound rather than inheriting them from either projection.",
    "progress_signal": "At a zero base with a positive witness, record which eligible labels each projection alone admits and the other excludes. A hit requires an empty list of positive eligible labels under the joint bound; emit x,w, the witness, and the degree of every eligible product."
  },
  {
    "idea": "Search the nonspecial vertex quotient of affine C₂ for a positive neighbor that changes lattice parity class but reflects the maximal alcove into the wrong quadrant.",
    "why": "Take s₀(X,Y)=(2−X,Y), s₁(X,Y)=(Y,X), s₂(X,Y)=(X,−Y), and J={0,2}. The orbit of (1,0) consists of odd-even and even-odd vertices. Diagonal reflections exchange the two classes. Each vertex has four incident alcoves, so reflecting to a positive-defect vertex need not carry its source maximum to its target maximum.",
    "compute": "Enumerate all quotient tops of minimal length at most 48 and their lower flags by the subword test. For each flag p below w, count distinct other flags below w obtained by reflecting p across X=k, Y=k, or X±Y=2k for integral k. Add 2 for the stabilizing reflections to get d_w(m(p)). Test eligibility exactly: the reflected alcove must occupy the quadrant at the target opposite the fundamental alcove across both axial walls.",
    "progress_signal": "Among zero bases, isolate those with a positive parity-changing image but no positive eligible parity-preserving image. Count how many positive diagonal images pass the quadrant test. Zero gives a certificate, with any failed positive diagonal image’s coset maximum as the witness."
  },
  {
    "idea": "Look for a hidden positive palindrome extension in the universal rank-three Weyl group, with Cartan diagonal 2, off-diagonal −2, generators a,b,c, and J={c}.",
    "why": "Here reduced words are unique. If x ends in c and an upward neighbor y does not, then yx⁻¹ is reduced with no cancellation at the join. It is a reflection exactly when it is an odd palindrome. Since |y|>|x|, this forces y=xp for a nonempty odd palindrome p starting outside c. Thus every ineligible upward neighbor has an explicit word form, with no conjugator cutoff.",
    "compute": "Test every reduced top w ending in c through length 14: 16,383 words before exchanging a and b. Build I_w from distinct reduced subsequences. For each vertex, delete each letter of its unique reduced word, cancel fully, and accumulate the resulting downward edges at both endpoints. For every zero base ending in c, separate its positive upward neighbors into palindrome extensions ending outside c and eligible products ending in c. Also test for a positive subsequence above x when both lists are empty.",
    "progress_signal": "A positive palindrome extension at a zero base shows the hiding mechanism actually occurs. If every upward neighbor ending in c has degree |w|, that extension is already an explicit witness; report the words and exact degrees. If no positive extension occurs, the bounded run rules out this mechanism throughout its range."
  }
]
