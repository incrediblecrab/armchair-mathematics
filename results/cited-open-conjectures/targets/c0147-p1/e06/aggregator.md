[
  {
    "idea": "Strip the common column from the closest near miss: μ=(4^m,3^m,1^m), λ=(2^(4m)), k=2. Start at m=3, then test the remaining m=2,…,8.",
    "why": "This has the cheapest new sign test. Removing the column preserves the Schur coefficient of P but removes 4m positive q-integer factors from the normalized coefficient of J. Positivity of the logged product does not imply positivity of the quotient.",
    "compute": "Write N for the requested normalized Schur coefficient, [j]=(1−q^j)/(1−q), and H_k(μ)=∏[arm+1+k·leg]. For b=4m and R=(1^b), divide N(μ+R,λ+R;2) by ∏_{i=1}^b[μ_i+2(b−i+1)], padding μ with zeros. Alternatively compute H₂(μ)[P_μ](E_b²−E_{b−1}E_{b+1}) by vertical Pieri, with E_j=e_j[(1+q)Y].",
    "progress_signal": "At m=3 the quotient starts q⁹(1+22q+251q²+1978q³). Degrees 13–94 are the new test; reciprocity covers the rest. In every search below, a hit is a tuple (μ,λ,k,d,c) with c=[q^d]N<0, independently recovered by (2.1), (1.1), and SSYT Schur conversion."
  },
  {
    "idea": "Complement the two-row cancellation family, then perturb it: μ=(3r+1,b), λ=(2r+1,r+1,b−1), b=2,3,4.",
    "why": "At b=2 the logged k=3 formula gives an exact quotient to test without recomputing a Macdonald polynomial. At b=3,4 only four or five two-variable basis coefficients are needed.",
    "compute": "For b=2 divide the original pair’s N by ∏_{a=2}^{3r−2}[a+2k]; use k=2 as a positive control and test k=3, r=3,…,20. For b=3,4 test r=3,…,10 and k=2,…,8. With n=|μ| and B=1+⋯+q^(k−1), expand s_λ[B(1+z)] through z^b in the monic basis P_(n−i,i)(1,z;q,q^k), i=0,…,b. Multiply the last coefficient by H_k(μ).",
    "progress_signal": "The complemented k=2 control starts with +q^r. The first perturbed test is (10,3)→(7,4,2) at k=2; its sign is not determined by the control."
  },
  {
    "idea": "Pair a rectangle with a one-box perturbation at the first admissible k. Use μ=(3k−1,3k−2,3) against both λ=(3^(2k)) and λ=(3^(2k−1),2,1), starting at k=3.",
    "why": "Every smaller specialization vanishes by the three-column width bound. At the threshold the two targets need just six and five partitions, respectively, and share the same Macdonald transition entries.",
    "compute": "In three variables form the dual Jacobi–Trudi determinant on Z=(1+⋯+q^(k−1))Y. Extract [P_μ] by descending monic elimination on [μ,β], then multiply by H_k(μ). The upper bounds β are (3k,3k) and (3k,3k−1,1). Test the paired targets for k=3,…,12. A nine-partition extension uses μ=(3h+1,3h−3,2), λ=(3^(2h)), k=h+1, β=(3h+3,3h−3), for h=3,…,20.",
    "progress_signal": "For the rectangular target the top monomial has coefficient q^(3k(k−1)). Both paired answers must vanish below degree k(k−1)/2. Test the normalized coefficients from that bound through the reciprocity midpoint."
  },
  {
    "idea": "Move off the unique surviving two-row source for λ=(m,m,m) at k=2. Start with μ=(8,7), λ=(5,5,5), and test k≥3.",
    "why": "In two variables s_(m,m,m)[Y+qY]=q^m(y₁y₂)^m Q_(m)(Y;q,q²), so only source (2m,m) survives at k=2. This tests where an exact zero stops being forced, rather than repeating the logged rectangular near miss.",
    "compute": "Recover F=[s_(5,5,5)]J_(8,7)(q,t) by horizontal strips and a three-variable alternant. Divide exactly by (q−t)(q²−t) to obtain G. For k=3,…,49 inspect q³[k−1][k−2]G(q,q^k)/(1−q)^13 through degree 17+11k.",
    "progress_signal": "The two exact roots check the extraction, and 17+11k is the reciprocity midpoint. A negative coefficient of G alone is not evidence against the conjecture."
  },
  {
    "idea": "Cover every k in the first affected degree band for μ=(7^r,3^r,2^r), λ=(3^(4r)), r=1,2, and for the complemented b=2 pairs with r=3,…,8.",
    "why": "Two t-layers suffice for infinitely many specializations. Monotonicity identifies the worst k at each offset, so there is no need to sample large k.",
    "compute": "Compute F=[s_λ]J_μ=F₀+tF₁ modulo t² and put L_j(A)=[q^j]A/(1−q)^|μ|. At d=k+h, 0≤h<k, the exact answer is L_(k+h)(F₀)+L_h(F₁). Since F₀ is a nonnegative Kostka–Foulkes polynomial, the minimum occurs at k₀=max(k_min,h+1). Use k_min=3 for the width-seven sources, or 4 for complemented pairs after their k≤3 checks. Once h exceeds both polynomial degrees and k_min, the minimum is a polynomial in h; isolate its real roots and test the integer intervals.",
    "progress_signal": "A negative minimum gives the explicit specialization k₀ and degree k₀+h. Nonnegative minima certify the entire band k≤d<2k for the tested pairs, not the higher degrees."
  },
  {
    "idea": "Extend threshold elimination to four variables: test μ=(3m−1,4,2,1), λ=(3^(m+2)) at k=m,m+1, and μ=(4k−1,3k−1,2k+1,k), λ=(4^k,3^k,2^k,1^(k−1)) at k=2,…,12.",
    "why": "Both families lie outside the completed scans. Grouping target rows in blocks of k gives a small dominance interval even when the degree grows: at most 16 or 40 partitions for the first family and 12 for the second.",
    "compute": "Use the three- or four-column dual Jacobi–Trudi determinant on (1+⋯+q^(k−1))Y. For the first family take m=5,…,10; the upper weights are β=(3m,6) at k=m and (3m+3,3) at k=m+1. For the second use β=(4k,3k,2k,k−1). Extract only weights in [μ,β], multiply [P_μ] by H_k(μ), and test through the midpoint.",
    "progress_signal": "The first three-column test is (14,4,2,1)→(3^7) at k=5; only degrees 10–118 need inspection. The four-column seed is (7,5,5,2)→(4,4,3,3,2,2,1) at k=2."
  },
  {
    "idea": "Use forced specialization roots to skip a provably nonnegative prefix for λ=(3^(2r)). Test μ=(3r+1,2r,r−1) and μ=(3r−1,2r+1,r), starting at r=3.",
    "why": "The width bound supplies more than isolated zero controls. Removing the forced factors exposes a constant t-layer that is nonnegative, giving an exact lower bound on the first possible negative degree.",
    "compute": "Let p=r for the first source and p=r−1 for the second, S=p(p+1)/2, and G=[s_λ]J_μ/∏_{j=1}^p(q^j−t). Then N=q^S G(q,q^k)∏_{j=1}^p[k−j]/(1−q)^(6r−p). For the first source test r=3,…,5 and k=r+1,r+2 by exact division or direct three-variable elimination. For the second, compute G₀+tG₁ modulo t²; substituting G₀+q^kG₁ in this formula is exact in degrees d<S+2k.",
    "progress_signal": "G₀ is a shifted Kostka–Foulkes polynomial, so d<S+k cannot give a negative. Reuse the threshold results for the overlapping seeds (10,6,2), k=4 and (8,7,3), k=3; the new tests are other specializations or previously unchecked degrees."
  },
  {
    "idea": "Move one box across a cut where two known transition coefficients factor. Prioritize k=2, λ=(15,12,9,4,4,3,1,1), changing μ₀=(16,14,6,6,4,2,1) to μ=(16,14,7,5,4,2,1).",
    "why": "The control multiplies two leading +1 cancellations. The move breaks exactly one prefix equality by one box. This is costlier than the plethystic threshold tests, but probes a different source of cancellation.",
    "compute": "Compute only the monomial row [m_ν]P_μ by horizontal strips on λ≤ν≤μ, then solve the ordinary SSYT Kostka system in descending dominance order. Multiply [s_λ]P_μ by ∏[arm+k(leg+1)]. The seed interval has at most 576 partitions; test d=0,…,224. For six-row extensions, splice the logged two-row and balanced-rectangle pairs in either order, then make the same row-four-to-row-three transfer; start at k=3 with (16,14,7,5,3)→(15,12,9,3,3,3).",
    "progress_signal": "The unperturbed k=2 control must begin with +q⁵. In either six-row construction the moved source permits only two first-three-row totals, providing an exact pruning check before the sign test."
  }
]
