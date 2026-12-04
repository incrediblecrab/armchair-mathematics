{
  "action": "deepen",
  "reason": "The evidence through n=512 favors Chen’s conjecture. Beyond that range, test a specific way the inequality could fail: excluding shapes with a higher occupied site may change the curvature of the right-tail LIS masses.",
  "hypothesis": {
    "idea": "Under fixed-n Plancherel measure, set X={λ_i−i}. Then LIS=k means max X=k−1. Test whether the correction from “k−1 is occupied” to “k−1 is the maximum” can reverse the log-concavity inequality.",
    "why": "Writing ρ(x)=Pr(x∈X) and ρ(x,y)=Pr(x,y∈X), the union bound gives L_k=max(0,ρ(k−1)−Σ_{y=k}^{n−1}ρ(k−1,y)) ≤ p_{n,k} ≤ U_k=ρ(k−1). Thus L_k²≥U_{k−1}U_{k+1} rigorously rules out a violation without assuming adjacent approximation errors cancel.",
    "compute": "At n=1024 and 2048, test every integer k from ceil(2√n) through floor(√(15n))+1. Compute the fixed-n one- and two-site probabilities exactly by applying n![t^n]e^t to the corresponding Poissonized discrete Bessel kernel determinants. Wherever the bounds do not certify log-concavity, reconstruct the three integer LIS counts from the cumulative Gessel determinants. Report a counterexample only with n, k, those counts, and their exact negative gap."
  }
}
