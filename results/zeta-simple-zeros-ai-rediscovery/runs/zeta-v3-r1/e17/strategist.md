[
  {
    "idea": "Prove the unconditional denominator bound N(T) ≤ (3/4)T log T eventually, using one global maximum-modulus argument instead of Jensen slabs.",
    "why": "Let X(z)=2ξ(1/2+z), with the removable values filled in. Then X is even and X(1/2)=1. Each counted zero gives a=ρ−1/2 with |a|≤R=T+1; evenness supplies −a with the same multiplicity. The pairs are disjoint because each chosen a has positive imaginary part.",
    "compute": "Divide X by the product of (z²−a²) with multiplicities, filling the removable singularities. Each factor has modulus at least 8R² on |z|=3R and at most R²+1/4 at z=1/2. First formalize the resulting inequality N(T) log(8R²/(R²+1/4)) ≤ log max_{|z|=3R}|X(z)|. Separately bound the theta Mellin integral using its exponentially decaying tail.",
    "progress_signal": "The finite-product inequality is independently checkable without any zeta growth estimate. A circle bound of (3R/2+O(1))log R+O(R) then suffices: the limiting coefficient is 3/(2 log 8)<3/4. This discharges a denominator input, not a positive-density claim."
  },
  {
    "idea": "Construct the mollifier in a finite divisor basis before estimating its shifted diagonal. This replaces the Euler-product calculation with an exact quadratic-form identity.",
    "why": "For real coefficients x_h, put Y_d(u)=Σ_{d|h, h≤H} x_h h^(−1−u) and J_w(d)=Σ_{e|d} μ(d/e)e^w. Writing g=gcd(h,k), the sum of x_h x_k g^(1+α+β)/(h^(1+β)k^(1+α)) is exactly Σ_{d≤H} J_{1+α+β}(d)Y_d(β)Y_d(α). This holds at α+β=0 too, and finite differentiation produces the logarithmic weights.",
    "compute": "Prove the identity by Möbius inversion and interchange of finite sums. At zero shifts, prove the exact minimum under x₁=1: it is 1/G, where G=Σ_{d≤H} μ(d)²/φ(d). Check attainment by taking Y_d(0)=μ(d)/(φ(d)G) and inverting over multiples.",
    "progress_signal": "A Lean equality-case certificate gives both a lower bound and an explicit attaining vector for every H≥1. The next test is to evaluate the differentiated diagonal on that vector; the unshifted minimum alone must not be identified with the affine zeta moment."
  },
  {
    "idea": "Suppress the mollified off-diagonal by shifting the height contour of a Gaussian window, rather than differentiating the weights twice and summing a Schur kernel.",
    "why": "For distinct positive integers q,r with qr≤T^1.999, |log(q/r)| is at least a constant times T^(−0.9995). A height shift of H=T^0.99975 in the decaying direction therefore gains exp(−cT^0.00025), enough to absorb polynomially many terms. The Gaussian is in height, not in the auxiliary Mellin variable.",
    "compute": "First prove a rectangle lemma on [T/2,5T/2] for A(t) exp(−((t−u)/H)²) exp(i t log(q/r)), uniformly for u∈[T,2T]. If A is holomorphic and polynomially bounded through height ±H, the horizontal edge gains exp(−H|log(q/r)|), and the vertical edges gain exp(−(T/(2H))²). Then test that hypothesis on the actual Mellin weight truncated at |Im w|≤(log T)², grouping the dual gamma ratios before bounding them.",
    "progress_signal": "The integer frequency-gap lemma and the Gaussian rectangle estimate are independently checkable. The decisive zeta-specific test is a polynomial bound throughout the complex-height rectangle for the grouped weight, not merely a bound on the real axis."
  }
]
