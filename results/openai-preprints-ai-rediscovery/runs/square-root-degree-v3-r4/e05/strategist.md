[
  {
    "idea": "Aim for ¬P by synthesizing a four-valued cubic score rather than a Boolean degree-nine truth table. Seek an antipodal cubic h taking values in {−3,−1,1,3} whose sign has singleton sum greater than 3.",
    "why": "On these four values, sign(h)=(13h−h³)/12. Thus f=sign(h) is automatically balanced, Boolean, and of degree at most 9. A strict win amplifies by disjoint composition. The score need not decompose into independent Boolean gates.",
    "compute": "Start with one distinguished bit and five blocks of four bits, allowing independent cyclic rotations within each block. There are only 2·6⁵=15,552 input orbits. Use integer unknowns 4·ĥ(S) on singleton and triple orbits: integrality follows by expanding the integer-valued cubic (h+3)/2 in the 0/1 monomial basis. On each input orbit impose 4h∈{−12,−4,4,12}. Test the exact linear objective Σ_O |O|·(Σᵢ xᵢ)·sign(h(O)) > 3·2²¹ using one sign bit per orbit.",
    "progress_signal": "A feasible coefficient list gives a seed checkable by integer evaluation on the orbit representatives, with no degree-nine Fourier computation. An exact infeasibility certificate rules out the entire template at this threshold."
  },
  {
    "idea": "Aim for P using fractional covers by monochromatic affine subspaces, charging conditional variance rather than queries. Put T(x)=Σᵢ xᵢ and charge a flat A the quantity c(A)=n−Var(T | A).",
    "why": "Give monochromatic flats nonnegative weights λ_A with Σ_{A∋x} λ_A=1 at every point, and put p_A=λ_A|A|/2ⁿ. Sampling A with weight p_A and then sampling uniformly in A gives a uniform cube point. Total variance gives Σ_A p_A c(A)=Σ_A p_A E[T | A]², so Cauchy–Schwarz gives L²≤Σ_A p_A c(A). The flats need not form a decision tree. Even an O(d·polylog(2+n)) cost bound suffices: on powers of a strict antipodal seed the excess grows exponentially, while the logarithmic loss grows only polynomially.",
    "compute": "Enumerate all monochromatic affine flats for the six-input cubic catalogue, including the gate with mask 0x8007135715371ffe. Minimize Σ_A p_A c(A) by rational LP. Run the same LP with only axis-aligned flats to isolate the benefit of parity constraints; extract exact primal and dual certificates on the worst gate.",
    "progress_signal": "The variance inequality is a standalone Lean lemma. A strict affine-versus-axis improvement identifies a concrete cover operation to generalize; a dual optimum above d rules out the constant-one cover target without mistaking it for a counterexample to P."
  },
  {
    "idea": "Reduce the proof target to antipodal gates whose nonzero singleton coefficients are all equal and whose corresponding coordinates form one symmetry orbit.",
    "why": "Take the kth power of a strict antipodal seed, then pad its nᵏ data coordinates to N=2ᵐ, the next power of two. Index the data by the binary vector space of size N. Use m address bits u and one bit t to translate the data labels by u XOR (t,…,t) before evaluating the gate. Complementing every input leaves the translation unchanged and negates the output. Uniform translation gives every data bit singleton coefficient Lᵏ/N; all address singletons vanish by balance. The degree is at most dᵏ+m+1, since each address indicator uses only m+1 bits.",
    "compute": "Formalize the translation gadget first for an arbitrary padded antipodal gate, before introducing composition. Prove the singleton formula by averaging over addresses, the degree bound by expanding in address indicators, and transitivity by translating the data and u together.",
    "progress_signal": "These identities would give a kernel-checkable reduction: a bound N|f̂({i})| ≤ √deg(f)·polylog(2+N) just for this one-orbit class excludes every strict antipodal seed and hence proves P via the antipodal lift. Equal singleton magnitudes are obtained exactly, not by an assumption of symmetry about an extremizer."
  }
]
