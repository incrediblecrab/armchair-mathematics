{
  "action": "synth",
  "reason": "The evidence favors the conjecture, but the large-n windows track the largest q, not the site where iteration most erodes positivity. Those sites can differ. The whole-row method can test both without assuming the proportional shoulder remains extremal.",
  "hypothesis": {
    "idea": "Once n exceeds 1280, the strongest erosion may occur between the Tracy–Widom region and the proportional shoulder. Search for it over complete non-dyadic rows.",
    "why": "Write r_k = −log q_k and H_k = Δ²log(1−q_k)/r_k, with Δ² the centered second difference. Then r′_k = (2−H_k)r_k exactly. At a positive row with all q < 1, H_k > 1 means the positivity margin shrinks, and H_k > 2 means q′_k > 1, giving a negative entry one iterate later.",
    "compute": "Start with n = 1281, 1536, 2047, 2049, 3072, 4095. Use exact Toda counts on the left and certified occupation bounds on the right, extending the exact prefix wherever bounds are inconclusive. At each depth track both max q and max H over sites with q > 3/8, retaining their neighbor stencils. Continue until the whole row is certified or a sign is unresolved. Refine in n around the largest H; verify any apparent failure by rebuilding its stencil from exact Gessel differences and reporting n, k, depth, and the negative integer."
  }
}
