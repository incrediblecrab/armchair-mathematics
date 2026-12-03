[
  {
    "idea": "Test the diagonal integral I = ⟨τ_d^p⟩_g at g = p(p−1)/2 + 1 and d = 1 + 3(p−1)/2. Start with (p,g,d) = (7,22,10), (11,56,16), and (13,79,19).",
    "why": "The conjectured exponent is p, while the Minkowski upper bound is p+1. Cyclically permuting the p marks fixes exactly one top-degree exponent tuple: (d,…,d). This lets one isolate its potential extra denominator digit without computing individual off-diagonal integrals.",
    "compute": "Let A(g,n) be the genus-g descendant n-point polynomial evaluated at all ones. Use the exact KdV recurrence (2g+n−1)A(g,n) = n³A(g−1,n)/12 + Σ_j binom(n,j)j²(n−j)² Σ_h A(h,j)A(g−h,n−j)/(2n), with 1 ≤ j < n, 0 ≤ h ≤ g, A(0,1)=1 and negative genera zero. Tabulate up to n=p and reduce p^(p+1)A(g,p) modulo p.",
    "progress_signal": "A nonzero residue is an exact certificate for I: after scaling, every summand is p-integral by Theorem 1.4, and every nonconstant tuple occurs in an orbit of size p. A zero residue rules out this particular diagonal witness."
  },
  {
    "idea": "Look for a failed cancellation in the τ₂ DVV equation at (p,g)=(5,22), starting with I = ⟨τ₂ τ₇³ τ₁₂⁴⟩₂₂.",
    "why": "The coefficient of I is 15, and every same-genus join coefficient (2d+1)(2d+3) is divisible by 5 for d=7,12. If the separating contribution has valuation at most −11, either a genus-22 integral exceeds the predicted exponent 11 or the nonseparating term already exceeds the genus-21 prediction 10.",
    "compute": "Set B_j = ⟨τ₀ τ₇^j τ₁₂²⟩_(8+2j). The entire separating contribution is S = 6B₀B₃ + 18B₁B₂: dimension forces exactly two τ₁₂ marks onto each side. Evaluate these four numbers by string reduction and exact recursion. Also test replacing one or two τ₁₂ marks by (τ₆,τ₇); this preserves dimension and divisibility of every join coefficient. Recompute the split multiplicities for each variant.",
    "progress_signal": "If ν₅(S) ≤ −11, evaluate the nonseparating term and the finitely many joins to isolate the offending integral, eliminating τ₀ and τ₁ by string and dilaton. Report its exponent tuple and reduced denominator, not S alone."
  },
  {
    "idea": "Test for a deficit rather than an excess at (p,g)=(17,24), the first genus where the conjecture requires 17³.",
    "why": "Theorem 1.4 already rules out 17⁴. Thus the question is exactly whether every residue 17³I mod 17 vanishes. At this genus the DVV equation makes a complete test much smaller than evaluating every partition independently.",
    "compute": "For a tuple with a mark d<8, pivot DVV at its smallest mark: (2d+1)!! is a 17-unit. After scaling by 17³, genus 23 vanishes by the Minkowski bound; the only surviving positive-genus split can be 8+16. A genus-zero split is dimensionally impossible since all remaining marks have exponent at least 2. Accumulate the split contributions modulo 17 from the scaled genus-8 and genus-16 tables with labelled multiplicities. Separately test the tuples with every d≥8 by exact recursion: they have at most nine marks, since Σ(d−1)=69.",
    "progress_signal": "A nonzero split contribution or a nonzero exceptional-tuple residue rules out a deficit. If both tables vanish throughout, unit-pivot DVV and induction on the number of marks certify that every admissible residue vanishes. Those complete zero tables and the recurrence would certify ν₁₇(D₂₄) ≤ 2; a sample of zeros would not."
  }
]
