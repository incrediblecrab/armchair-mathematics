{
  "action": "synth",
  "direction": "bound",
  "reason": "Combine the quotient Jacobian identity with exposed-vertex coefficient extraction to test a necessary condition in characteristic zero: for n ≥ 2, a polynomial-quotient F cannot have a Newton vertex involving every variable. The new step is polynomial interpolation at −1, which avoids both reduction modulo primes and analytic period arguments.",
  "hypothesis": {
    "idea": "Let m be exposed by an integral weight, with every mᵢ ≥ 1, and set h = x^(m−1). Prove two incompatible claims: the quotient hypothesis gives polynomial Gᵢ with hF = Σᵢ(F∂ᵢGᵢ − Gᵢ∂ᵢF), while exposure forbids this identity.",
    "why": "For quotient-coordinate lifts b₁,…,bₙ₋₁, J = Jac(F,b₁,…,bₙ₋₁) is a nonzero scalar modulo F. Thus h = q(b)J + Fr. Integrate q in b₁ and multiply by the Jacobian cofactor vector field that kills F,b₂,… and sends b₁ to J. This field has zero divergence, giving a primitive for q(b)J/F; the regular remainder r has a polynomial primitive. Start with n = 3, where the cofactor field is simply ∇b₂ × ∇F.",
    "compute": "Write F = c x^m + T. For fixed A,s, prove c^(−k)[x^(km+s)]AF^k is polynomial in k: its binomial expansion has j-th term binom(k,j)c^(−j)[x^(jm+s)]AT^j, and the strict weight gap bounds j independently of k. Multiply the proposed identity by F^(k−1) and extract x^(km+m−1). The left coefficient is c^k. On the right, rewrite each term as ∂ᵢ(GᵢF^k) − (k+1)GᵢF^(k−1)∂ᵢF; coefficient extraction from the derivative supplies the factor (k+1)mᵢ. After normalization this gives 1 = (k+1)Q(k) for every k ≥ 1. Evaluate the polynomial identity at −1."
  }
}
