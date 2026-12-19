Verifier confirmed a counterexample.

CONSTRUCTION:
Use exactly n=12 variables, λ=(22,20,18,16,14,12,10,8,6,4,2,0), α=(11,11,11,11,11,11,11,11,11,11,11,11), k=30. Extract [x^α t³⁰] after substituting −t in the question’s polynomial.

VERIFIER:
VERDICT:
{"refutes":true,"reason":"In exactly 12 variables, for λ=(22,20,18,16,14,12,10,8,6,4,2,0), the coefficient of (x₁⋯x₁₂)¹¹t³⁰ in P_λ(x;−t) is −18757452859977172637621779. Every adjacent gap is 2, so this negative monomial coefficient refutes the statement.","certificate":"I computed the coefficient by finite-variable Hall–Littlewood branching, independently of the reported Schur–Kostka difference. For a weakly decreasing row p of length d and sum 11d, let F(p) be the coefficient of (x₁⋯x_d)¹¹ in the normalized P_p(x;−t). Start with F((11))=1. Sum over rows q of length d−1 with p_i≥q_i≥p_{i+1} and sum 11(d−1); each contributes F(q) times the product of 1−(−t)^{m_j(q)} over positive j for which m_j(q)=m_j(p)+1, where m_j counts entries equal to j. Exact integer arithmetic modulo t³¹ gave [t²⁹]F(λ)=374788676306364574513742376 and [t³⁰]F(λ)=−18757452859977172637621779. All parts of λ are distinct, so its normalization factor is 1 and this is the polynomial in the question."}

