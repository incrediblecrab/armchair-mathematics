[
  {
    "idea": "Attack P by induction on ambient total degree along a principal divisor. This gives an elementary proof route for the full n=1 case without descending any derivations.",
    "why": "Identify A with its image in R=ℂ^[n+1]. Suppose f∈A has positive total degree and B⊂A contains, for every a∈A, a representative b of a modulo fA with deg b≤deg a. Write a=b+fq. Either q=0 or deg q<deg a, so induction gives A=B[f].",
    "compute": "Formalize the filtered division lemma, then take n=1. Since A[w]≅ℂ[x,y], A is a one-dimensional UFD: factorization descends to constants by additivity of w-degree. Choose a prime element f. Then (f) is maximal and A/(f)=ℂ by Zariski's lemma. Scalar representatives satisfy the degree bound automatically, and positive ambient degree makes f transcendental.",
    "progress_signal": "A Lean proof of the n=1 instance. For higher n this isolates a checkable target: find f and n−1 lifts whose polynomial expressions represent residue classes without increasing ambient degree. Unfiltered generation of A/(f) alone is not enough."
  },
  {
    "idea": "Attack not-P by constructing an affine fivefold X as a second additive torsor over the quotient of a free additive action on affine five-space.",
    "why": "Two additive torsors X,Y over the same base have isomorphic cylinders if both total spaces are affine: their fiber product is a trivial additive torsor over each. Take Y=ℂ⁵ with coordinates a,b,u,v,w. Set t=av−bu, c=1+t, p=cu−aw, q=cv−bw. The base is S=Q∖V(a,b,c), where Q is the affine hypersurface aq−bp=ct. Translation in direction (a,b,c) on (u,v,w) makes Y→S a torsor, as seen on D(a), D(b), D(c).",
    "compute": "Define X in Q×ℂ³ by a²V−bU=t², c²U−a²W=p(aq+ct), c²V−bW=q². Check compatibility by a²q²−bp(aq+ct)=c²t². The first equation excludes a=b=c=0. On the three opens the free coordinates are respectively U/a², V/b, W/c², with additive transitions. This gives a concrete finite-type candidate with X×ℂ≅ℂ⁶.",
    "progress_signal": "Certify the cylinder first. Then distinguish the two torsor classes at the generic point of the deleted plane: their D(a)∩D(b) cocycles are t/(ab) and t²/(a²b). Multiplication by a kills the first class but not the second, since a,b are regular parameters and t is a unit there. This distinguishes torsors over S, not their absolute total spaces; an intrinsic obstruction on X is still required for not-P."
  },
  {
    "idea": "Prove P for slices homogeneous of positive degree in a nonnegative grading, allowing arbitrarily many weight-zero parameters.",
    "why": "Let z denote the weight-zero variables and y the variables of weight exactly deg s. Homogeneity forces s=Σ aᵢ(z)yᵢ+h with h independent of y. Set every positive-weight variable to zero in the verified identity Σ bⱼ∂ⱼs=1. Only the y-partials survive, so the row (aᵢ) is unimodular over ℂ[z]. Quillen–Suslin completes it to an invertible matrix; its first new variable is Σ aᵢyᵢ, and a shear adds h.",
    "compute": "First formalize rectification with an explicit row-completion matrix and inverse, without needing a Lean implementation of Quillen–Suslin. Test s=z₁u+z₂v+(1−z₁²−z₂²)r+tᵈ for arbitrary d≥3: adding z₁ times the first row entry and z₂ times the second to the third produces 1.",
    "progress_signal": "A degree-unbounded cancellation theorem with a checkable matrix certificate, including examples with no constant direction differentiating s to 1. The remaining general-P question on this route is whether an arbitrary slice admits suitable ambient generators and such a grading."
  }
]
