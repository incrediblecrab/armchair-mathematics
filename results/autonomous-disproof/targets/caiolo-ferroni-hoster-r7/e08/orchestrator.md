{
  "action": "deepen",
  "reason": "Search elementary split matroids with constraints at several ranks. Paving tests only hyperplane constraints, and spike relaxations move the gamma polynomial in one direction. Mixed-rank constraints allow several independently adjustable changes while keeping exact flag counts tractable.",
  "hypothesis": {
    "idea": "One large low-rank flat together with a packing of smaller high-rank flats can destroy real-rootedness. On [n], declare I independent when |I|≤r and |I∩H_i|≤k_i for every block. Require 0<k_i<|H_i|, k_i<r, n−|H_i|≥r−k_i, and |H_i∩H_j|≤k_i+k_j−r for distinct blocks.",
    "why": "The overlap bound prevents a set of size below r from reaching two caps. Consequently each proper uniform flag lost is attributable to one block, and each new flag containing a saturated block is unaffected by the others. This gives the additive formula Γ_M=Γ_U+Σ_i(Γ_i−Γ_U), where U=U_{r,n} and Γ_i is for the single-cap matroid. The search can therefore screen block multiplicities before constructing the blocks.",
    "compute": "Precompute single-cap vectors by truncating U_{k,h}⊕U_{n−h,n−h} to rank r, with h=|H|. Start at ranks 5 and 6: vary one long block with k≤r−2 and pack blocks with cap r−1, screening exactly for γ₁²<4γ₀γ₂. Extend through rank 12 with two or more block types and square-free Sturm counts. For any hit, realize the multiplicities with an explicit block list satisfying every overlap bound, then independently compute H* by Möbius inversion on its flats and certify the nonreal roots by Sturm count. Discard unrealizable multiplicities."
  }
}
