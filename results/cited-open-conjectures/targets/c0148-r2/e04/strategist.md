[
  {
    "idea": "Look for a Schur coefficient that vanishes at q=1 but not identically, starting with μ=(5,4,2,1) and (5,3,2,1,1), h=1,…,8. Such a polynomial must have a negative coefficient.",
    "why": "The log favors positivity, but its support tests do not distinguish a zero forced in every degree from cancellation between degrees at q=1. This test screens all 77 Schur targets of size 12 at once.",
    "compute": "Write Lλ(h)=[sλ]Fμ,h(1). It has degree at most 12 in h: each shifted numerator term q^(a+bh) contributes binom(a+bh,12) at order 12 in q−1. Interpolate Lλ from h=−j, j=1,…,13. At those nodes (2.1) gives the nonsingular power-sum Gram diagonal zρ/j^ℓ(ρ), and (1.1) supplies the multiplier ∏c(−arm(c)−j(leg(c)+1)). Flag Lλ(h)<0 or Lλ(h)=0 with λ dominated by μ.",
    "progress_signal": "For a flagged pair, recover the actual signed coefficients by balanced-base evaluation. Set D=hS+A−12, r=ℓ(λ), and choose an integer Q>2r!(2r)^12 binom(D+11,11)+1; the bound follows from (2.5), Vandermonde extraction and division by (1−q)^12. At q=Q interpolate [sλ]J in t from S+1 integer nodes t>1 before setting t=Q^(−h). A negative balanced digit of F’s Schur coefficient gives the exact degree and value; an identically zero polynomial is not a hit."
  },
  {
    "idea": "Test overlapping box transfers in six rows: take h=2, μ=(12,10,8,6,4,2), and every target in the dominance interval from λ=(11,9,7,7,5,3) to μ.",
    "why": "Moving three boxes from the first three rows to the last three creates several paths contributing to the same Schur coefficient. Unlike the resonance searches, this example has a nonzero top coefficient and no eigenvalue collision with μ. Its size is 42, but the prefix-sum deficits (1,2,3,2,1) bound the interval by just 144 partitions.",
    "compute": "Use the six-variable first Macdonald operator directly at t=q^(−2). With Mτρ=[sτ]D₆sρ and Eτ=Σᵢq^(τᵢ−2(6−i)), descend through the interval by fτ=(Σρ>τ Mτρ fρ)/(Eμ−Eτ), where fτ=[sτ]Fμ,2. Compute M by branching the shifted variable out of sρ and extracting with the Vandermonde. Here Eμ=6q², which no other partition attains, so exact Laurent-polynomial division needs no perturbation.",
    "progress_signal": "The cell product gives the starting checkpoint fμ=q^161(1+q)^21. Scan every computed fτ, not the signed path contributions: a negative coefficient identifies (μ,2,τ,d), while nonnegativity exhausts this entire interval."
  },
  {
    "idea": "Test tall three-column targets for μ=(3⁴,2³,1³) at h=4,5, including λ=(3³,2⁴,1⁴).",
    "why": "These targets are beyond both the two-column-target tests and the five-variable cutoff. Choosing h>3 removes poles from the individual vertical Pieri factors, so the cancellation being tested is the actual change of basis rather than a resonance artifact.",
    "compute": "For each of the 48 partitions α of 21 with at most three parts, expand eα by successive Macdonald vertical Pieri steps as Σρ Mαρ Pρ. Every intermediate diagram has width at most three. For each three-column λ dominated by μ, solve the same triangular system M bλ=(K_{λ′,α})α, since [sλ]eα=K_{λ′,α}. Multiply bλ,μ by the cell product (1.1) and q^(93h)/(q−1)^21, with exact division.",
    "progress_signal": "Scan the normalized Schur polynomials through degree 366 at h=4 and 459 at h=5. A negative entry after normalization is a certificate; negative entries of the inverse Pieri matrix alone are not."
  }
]
