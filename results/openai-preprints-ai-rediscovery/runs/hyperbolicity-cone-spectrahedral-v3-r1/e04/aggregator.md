[
  {
    "idea": "Use extremal line roots to constrain the coefficient matrices of every normalized pencil.",
    "why": "Low cost, with an immediate size bound and identities that remain valid at arbitrary size. After common-kernel compression and congruence, Aᵢ ⪰ 0 and ΣAᵢ = I. Translation along 1 identifies the largest line root at x with λmax(ΣxᵢAᵢ), regardless of the determinant multiplier.",
    "compute": "Normalize p(1)=1 and put μᵢ=∂ᵢp(1), μᵢⱼ=∂ᵢ∂ⱼp(1). At x=eᵢ, obtain λmax(Aᵢ)=μᵢ, hence N=Σtr(Aᵢ)≥Σμᵢ=d. For d≥2 and μᵢ>0, the nonzero-root branch at eᵢ+s eⱼ satisfies t²−(μᵢ+sμⱼ)t+sμᵢⱼ=0. Differentiate at zero and test both signs of s on the top eigenspace Pᵢ.",
    "progress_signal": "Prove PᵢAⱼPᵢ=(μⱼ−μᵢⱼ/μᵢ)Pᵢ for i≠j. The graph cubic at 1 gives PᵢAⱼPᵢ=Pᵢ/12 and the sharp bound N≥3 without boundary divisibility. Equality N=d forces every nonzero Aᵢ to have rank one; larger sizes remain possible."
  },
  {
    "idea": "Require coordinate contractions of the Vámos polynomial to be compressions of the same pencil.",
    "why": "This tests compatibility across quadratic cones, not their already-known individual spectrahedrality. The compression spaces U_S=ker(Σᵢ∈S Aᵢ) satisfy U_{S∪T}=U_S∩U_T at every pencil size.",
    "compute": "Let q_S be the leading coefficient in R of p(x+R1_S), with positive remaining degree. Show that the least line root converges to that of q_S, while the Rayleigh minimum of L(x)+R L(1_S) converges to the minimum on U_S. For Vámos pairs A=12, B=34, C=56, D=78, exclude all pair unions except C∪D. At v=e₇−e₈, coefficient extraction gives q_A(t1−v)=12t² and q_C(t1−v)=13t²−1.",
    "progress_signal": "A parent pencil must compress A₇−A₈ to zero on U_A and to a matrix with extreme eigenvalues ±1/√13 on U_C. These are exact constraints to combine across pairs, not yet a contradiction."
  },
  {
    "idea": "Turn a rational boundary graph into a two-point polynomial Gram identity and a common SOS multiplier for its supporting slacks.",
    "why": "This uses the verified graph-transfer lemmas but does not stop at determinant divisibility. The kernels come from the pencil itself, so the necessary identities survive every determinant multiplier.",
    "compute": "For a genuine boundary z=−b/a with coprime a,b, clear denominators in a homogeneous null vector v of aB−bA_z, where B(x)=ΣxᵢAᵢ. Coprimality gives A_z^(1/2)v=a h; definiteness above the graph gives h≠0. Put gᵢ=Aᵢ^(1/2)v. Pair the null equations at x,y to get (b(x)a(y)−b(y)a(x))h(y)ᵀh(x)=Σᵢ(xᵢ−yᵢ)gᵢ(y)ᵀgᵢ(x). Check the cubic by `ring` with h=1 and gᵢ(x)=∏ⱼ≠ᵢxⱼ.",
    "progress_signal": "Differentiation gives one nonzero multiplier ‖h(v)‖² making every slack a(v)²(∇(b/a)(v)·u−(b/a)(u)) SOS as a polynomial in v, for graph-patch points u. A negative proof must exclude all h; failure at the minimum kernel degree deg(a) excludes only that degree."
  },
  {
    "idea": "Glue two marked pencils by a Kronecker product that eliminates a shared scalar.",
    "why": "This is a low-cost constructive closure test. Unlike rank-one gluing, it allows singular marked coefficients of arbitrary rank and does not require either determinant to equal its input polynomial.",
    "compute": "For symmetric H,J and nonzero PSD A,C, prove H⊗C+A⊗J+zA⊗C ⪰ 0 iff there are s+t=z with H+sA ⪰ 0 and J+tC ⪰ 0. For necessity, test product vectors and take the independent suprema of −vᵀHv/(vᵀAv) and −wᵀJw/(wᵀCw); extend to zero denominators by continuity.",
    "progress_signal": "At z=0, two graph-cubic pencils should give determinant 81e₅ on the five-dimensional compression. For general inputs at+b and ct+d on disjoint variables, the remaining target is cone equality for zac+bc+ad, not just equality of thresholds on a positive patch."
  },
  {
    "idea": "Border copies of a quadratic derivative pencil to construct multiaffine cubic cones.",
    "why": "For p=za+b, a certificate ℓ−b/a=ΣvⱼᵀC⁻¹vⱼ makes the Schur complement exactly z+b/a. The choice of pencil C for a matters; failure of the proposed 20×20 Gram test for one C would not reject the construction.",
    "compute": "For a=e₂(y), b=e₃(y) on four variables and s=Σyᵢ, use 3b=sa−Σyᵢ²(s−yᵢ). Take C=sI+ΣyᵢΓᵢ with real symmetric anticommuting involutions. For a unit +1 eigenvector uᵢ of Γᵢ, check uᵢᵀC⁻¹uᵢ=(s−yᵢ)/(2a) using C(sI−ΣyᵢΓᵢ)=2aI. Thus ℓ=s/3 and columns √(2/3)yᵢuᵢ give an explicit certificate.",
    "progress_signal": "Verify that the extra derivative factor a does not cut down the target cone, including where C is singular. This yields a benchmark for testing which other cubics admit the same bordering identity."
  },
  {
    "idea": "Use Clifford matrices to give one polarization step an exact determinant-power representation.",
    "why": "For an exact starting determinant this is stronger than merely matching its boundary: the updated determinant is a power of the split polynomial with no unwanted factor.",
    "compute": "Start with L=diag(x₁,x₂,x₃)+s11ᵀ+zI₃ and F=det L. Stack the real quaternion left-multiplication matrices for 1,i,j into V, scaled by 1/√3. Verify Vᵀ(L⁻¹⊗I₄)V=(∂zF/(3F))I₄. The determinant lemma then gives det(L⊗I₄+(w−z)VVᵀ)=(F+(w−z)∂zF/3)⁴.",
    "progress_signal": "Check VᵀV=I₄, so the new z-coefficient is a projection, and check definiteness at w=z. Iterating requires a new argument: the first update starts from F, whereas the next starts from a power."
  },
  {
    "idea": "Represent a polarization step as a directional derivative of a larger symmetric determinant.",
    "why": "This offers a different size tradeoff from the Clifford construction. The derivative identity is inexpensive to verify; the substantive test is whether the trace-form pencil handles a singular derivative direction.",
    "compute": "For F=det L, A=∂zL, X=diag(L,w−z), D=diag(A,m), differentiate det(X+sD)=(w−z+ms)det(L+sA). For D in the form diag(Iᵣ,0), write X in blocks H,K,B with B positive definite. Complete the square in tr(XUDU) under tr(DU)=0: at fixed trace-zero upper block S of U, the minimum over its off-diagonal block is tr((H−KB⁻¹Kᵀ)S²).",
    "progress_signal": "Match this minimum to the determinant derivative of the same Schur complement, then prove closure at singular B. Starting from det L=Fh instead of F introduces a derivative of h and does not justify a general split."
  },
  {
    "idea": "Use compactness to turn fixed-size infeasibility into finite witnesses, and isolate what a Baire argument would still need.",
    "why": "This clarifies the quantifiers in a size-based negative route. Closedness is checkable, but no proposed family yet supplies the required dense obstructions.",
    "compute": "Fix variable count, degree d>0, and p(1)=1. For each compressed size n≤N, the normalized tuples Aᵢ ⪰ 0, ΣAᵢ=I form a compact set. Pass least-root equality to limits using continuity of λmin and of ordered roots of monic real-rooted polynomials. Use the finite intersection property on rational directions.",
    "progress_signal": "Prove the size-at-most-N locus is relatively closed and failure at fixed N has a finite rational-direction witness. To obtain one counterexample by Baire, every such locus must have empty interior in the same nonempty Baire family; a sequence of increasing lower bounds is insufficient."
  },
  {
    "idea": "Use Fourier mixing as a small exact benchmark for full polarization.",
    "why": "This tests all splits of one variable at once, but only for a product family. Its low cost and explicit limitation make it a benchmark rather than a general strategy.",
    "compute": "For the normalized 3×3 Fourier matrix U, use Cauchy–Binet and complementary minors to verify det(diag(y)+U diag(w)U*)=Σₖ e₃₋ₖ(y)eₖ(w)/binom(3,k). Realify to a definite 6×6 symmetric pencil and specialize every wⱼ to z.",
    "progress_signal": "Recover ∏ᵢ(yᵢ+z) under specialization. At size four, flat entries and flat two-by-two minors would require four equidistant points on the unit circle, excluding this mixing ansatz but not other pencils."
  }
]
