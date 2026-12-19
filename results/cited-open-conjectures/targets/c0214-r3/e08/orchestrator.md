{
  "action": "synth",
  "reason": "The evidence favors the conjecture. Proving the connected-interval slope bound would settle every coefficient; another width search would settle only finitely many shapes.",
  "hypothesis": {
    "idea": "Combine the path bijection, signed cofactor expansion, and residual bound into one proof that every connected nonempty interval has positive slope.",
    "why": "Disconnected intervals have zero slope by factorization. Thus the connected bound would make log Z entrywise nonnegative, and every coefficient matrix (log Z)^j/j! would be entrywise nonnegative as well.",
    "compute": "Prove endpoint compatibility and the cofactor signs before continuation to t=0, treating r=0 and coincident start abscissae when μ_r=1 explicitly. For a seam check that must change the answer, take λ=(8,a,3), μ=(1), and compare a=4 with a=5. The cofactor formula predicts T₅−T₄=3u(1−u)^3, hence F₅′(0)−F₄′(0)=3∫₀¹(1−2u)u⁷(1−u)⁴du=−1/5720. Check that signed difference independently by strict-chain counts. It tests the correction term, not merely the positivity of both slopes."
  }
}
