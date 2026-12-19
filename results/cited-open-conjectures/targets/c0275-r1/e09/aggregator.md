[
  {
    "idea": "Audit the affine proof by inverting its recursion on the whole flat lattice.",
    "why": "No counterexample is known, and the evidence favors (2). This is the highest-leverage check: it tests the passage from the established central factors to the affine exponents without repeating the same inductive cancellation.",
    "compute": "For flats H≤K of N=M/g, set T(H,K) equal to the tope count of (N|K)/H. Verify T=|μ|*ζ and hence T⁻¹(H,K)=(−1)^(rk K−rk H)T(H,K). Put A_K=A|(K∪{g}), C_HK=det V((N|K)/H), and X_K=(∏_{H<K} C_HK^{|B(A_H)|})/det V(A_K). Independently justify the Gram-block recursion from covectors, then compare ∏_K X_K^{T⁻¹(K,E₀)} with Jacobi’s det V_U/det V, factor by factor. Check the shelling and bounded-tope count hypotheses on the minors actually used, especially when contraction makes an element parallel to g.",
    "progress_signal": "A general exponent match establishes (1), hence (2) by Corollary 7.1. A concrete audit case is the positive Pappus resolution 2-summed at X with alternating U₂,₄, then generically lifted by positive dual lex-extension in the supplied label order. Its independent 115-tope face determinant has target [11]_t^26[8]_t^16[6]_t^6[3]_t^29, t=q². A recursion failure alone is not a counterexample."
  },
  {
    "idea": "Prove (2) directly by extracting one multivariate divisor at a time.",
    "why": "This avoids proving all of (1). Keeping the weights distinct also prevents different flats with equal-size complements from concealing an exponent error.",
    "compute": "For a proper cyclic flat K, write J=E₀∖K and take |J|>1. Work separately at b_J=1 and b_J=−1. Project each bounded local tope off the local unbounded topes and lift along the topes of N/K. For a surviving unbounded column, choose its nonzero infinity covector in N/K with proper zero flat L. Interpolate the column on L using V((N/K)|L)⁻¹, whose denominators involve only L. Verify that the lifted row block factors through V(N/K), with all projection and interpolation coefficients regular at the chosen divisor.",
    "progress_signal": "Extract β(N/K)μ⁺((N|K)*) copies of each divisor from det V_U. Check that the full affine determinant is a unit there; combine divisors before specializing b_i=q. The normal-crossing bounded-block identity, degree 2r|B|, and monicity would then give equality, not merely agreement at selected roots."
  },
  {
    "idea": "Test the affine projection in a parallel strip inserted after lifting.",
    "why": "This gives a small symbolic test of the distinction between full and unbounded deletion fibers. It also checks a product of two independent weights, information that a univariate determinant cannot recover.",
    "compute": "Let P be the logged positive XYZ resolution, A the dual of the positive label-order lex-extension of P* by g, and A′=A extended by x=[X+,g+]. Put a=b_X, b=b_x, γ=(1−a²)(1−b²)/(1−a²b²), and R=det V_U/det V. Project each strip vector onto its two adjacent outer vectors. Verify from infinity faces which vectors survive in V_U, then test R(A′)=R(A)|_{b_X=ab} R(A/X) γ^(−19). The exponent uses the 19 bounded topes of the section, not its full tope count.",
    "progress_signal": "Independently compare the 67-by-67 common-face determinant with [10]_t^13[8]_t^4[7]_t^6[6]_t^4. One unequal exact specialization refutes (2); 202 distinct integer squares certify agreement by the degree-201 bound in t."
  },
  {
    "idea": "Merge the series-stretch and unequal-weight tests into one compressed face determinant.",
    "why": "One enumeration of 20 bounded topes tests arbitrarily large nonrealizable examples. It is cheaper to vary a class size here than to enumerate a new lifted face lattice for each parameter.",
    "compute": "Extend the positive Pappus resolution P by g=[A+,B+,D+], replace each finite label i by m_i positive parallel copies, then dualize. Verify that bounded topes are constant on each class and that an active class of a base face lifts with any nonempty support. With x_i=(−q)^m_i, the expanded entry is (t−1)^(−3)(∏_{i∈Sep}x_i) Σ_G ∏_{i≠g:G(i)≠0}(x_i²−1), summing over base common feasible faces. For m(J)=Σ_{i∈J}m_i, compare with [m(E₀)]_t^13 ∏_L[m(L)]_t ∏_i[m_i]_t^{c_i}, where L runs over the eight retained triple lines and c_i is 4 on A–F and 5 on X–Z.",
    "progress_signal": "Start with m_i=2^(i−1) in ABCDEFXYZ order at q=2: all subset sizes are distinguished and a wrong integer determinant is decisive. For a whole one-class family, fix the other multiplicities and interpolate in x_i² over Q(q): after clearing the common denominator, both determinants have degree at most 20 in that variable, so 21 values suffice."
  },
  {
    "idea": "Test lift independence for sparse paving directions, with an exhaustive fallback on the resolved Pappus dual.",
    "why": "The logged all-lifts test concerned directions P, not P*. The dual case offers both a local symbolic calculation and an exhaustive search including nonlexicographic lifts; neither requires assuming mutation connectivity.",
    "compute": "For a circuit-hyperplane K, use the Boolean tensor-product inverse to compute the residual diagonal after projecting off all cube words except an antipodal pair. With f_J=1−b_J² the target is ∏_{i∈K}f_{ {i} }/f_K, independent of which word is bounded. Verify cross-block cancellation separately. For a direct check on P*, assign signs at g to the 20 antipodal cocircuit pairs of P; fixing the ABC sign up to reorientation leaves 2^19 assignments before filtering by the chirotope axioms. Dualize each accepted extension, check feasible zero-set independence, and form its 20-by-20 face matrix.",
    "progress_signal": "Compute det S modulo Φ₃(t)^21 and Φ₉(t)^13. Two zero remainders certify the entire prediction [9]_t^13[3]_t^8: their product has degree 120, the determinant is even in q with t-degree at most 120, and det S₀=1. A nonzero remainder plus the accepted sign word identifies an explicit failing lift."
  },
  {
    "idea": "Force a single lift mutation below two incomparable flats whose intersection has zero exponent.",
    "why": "This isolates one changed localization on two 56-tope matrices. It is a cheaper first test of a shared infinity stratum than gluing two large nonrealizable summands.",
    "compute": "Replace labels 1 and 2 of the logged Ringel seed by series pairs (1a,1b) and (2a,2b), positive parallel pairs in the dual. Lex-extend the dual by g=[1a+,2a+,7+,8+,9+,3±] and dualize back. Only the cocircuit pair supported on {3,4,5,6} changes localization. Verify normal crossing and construct both face matrices. The contraction by the intersection of the two nine-element cyclic flats is U₁,₂ ⊕ U₁,₂, so its β is zero; the target is [11]_t^21[2]_t^70.",
    "progress_signal": "At q=2 the target is 83 modulo 101. A different residue for either named sign certifies failure. If both pass, q=0,…,280 gives a full polynomial comparison for each sign, unlike nullity at t=−1, which cannot measure order 70 in a 56-row matrix."
  },
  {
    "idea": "Cut a nonrealizable affine product by one freely placed hyperplane.",
    "why": "This supplies a structurally different, inexpensive test: deleting the cut restores a product, while contracting it gives a planar section. Those two minors independently check the bounded index count.",
    "compute": "Point the logged Ringel matroid at g=9. Parallel-connect it along g with the rank-two arrangement (g,a,b)=(t,y,y−t), then lex-extend by h=[1+,2+,a+,g+]. Check normal crossing and recover Ringel by deleting a,b,h. The direction matroid is a free extension of U₂,₈ ⊕ U₁,₂; its proper cyclic-flat contributions predict [11]_t^7[3]_t^21[9]_t^7.",
    "progress_signal": "Deletion and contraction give 21+35=56 bounded topes. Compare the resulting 56-by-56 face determinant directly; q=0,…,168 certifies the degree-168 identity, and any one unequal value suffices for a counterexample."
  },
  {
    "idea": "Double X,Y,Z on the Pappus line being resolved, retaining the unresolved arrangement as a control.",
    "why": "Unlike the logged doubling of A,B, this changes the very flat destroyed by resolution. In the test, six incidence flats and three flats formed from doubled pairs all contribute [8]_t, but with different dual Möbius multiplicities.",
    "compute": "In both the unresolved configuration and its positive XYZ resolution, add positive parallel copies x,y,z of X,Y,Z, then take the lift by positive dual lex-extension in ABCDEFXYZxyz order. The control target is [12]_t^12[10]_t^9[9]_t^2[8]_t^12[6]_t^7; the resolved target is [12]_t^13[10]_t^12[9]_t^2[8]_t^15. Build the bounded matrices from feasible common faces and evaluate division-free at q=2+u in F₁₃[u]/(u²⁰).",
    "progress_signal": "The predicted first nonzero powers are u¹⁹ for the control and u¹³ for the resolution. A wrong control residue flags a computation error; a verified wrong resolved residue certifies a counterexample. If the local test passes, 373 distinct integer squares certify the full resolved determinant."
  }
]
