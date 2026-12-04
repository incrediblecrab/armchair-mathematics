{
  "action": "deepen",
  "reason": "The shell estimates leave open whether the detected modes actually stretch vorticity. Test a geometric obstruction that distinguishes aligned vorticity from stretching, even when the shell energies are identical.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Set Z(t)=‖ω(t)‖₂² and r(t)=(1+Z(t))^(−1/3). Where |ω(y)|>1, let b(y,t) be the supremum of |sin angle(ω(x),ω(y))|/√|x−y| over |ω(x)|>1 and 0<|x−y|<r(t); take b=0 elsewhere or for an empty supremum. Prove that finite-time breakdown requires ∫₀ᵀ ‖bω‖₂² dt=∞.",
    "why": "The adaptive radius makes the far-field strain coefficient at most C r(t)^(−3/2)√Z ≤ C(1+Z), which is time-integrable by dissipation. The proposed obstruction therefore tests alignment only at nearby pairs of high-vorticity points, without demanding uniform Hölder control everywhere.",
    "compute": "Split the Biot–Savart stretching integral into low-vorticity, far, and near high–high terms. For the last term, apply the fractional integral estimate I₁⁄₂:L²→L³ to b|ω|, targeting C‖bω‖₂√Z‖∇ω‖₂. Handle the low-vorticity source by an L³ Calderón–Zygmund estimate rather than taking absolute values in its singular kernel. Include curl f and check that absorption gives (log(1+Z))′ ≤ Cν(1+Z+‖bω‖₂²+‖curl f‖₂²), sufficient for an enstrophy restart."
  }
}
