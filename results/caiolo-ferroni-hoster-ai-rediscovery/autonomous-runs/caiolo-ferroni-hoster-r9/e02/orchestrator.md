{
  "action": "deepen",
  "reason": "The doubled Vámos calculation found common root separators under paired block sizes. The rank-twelve construction tests whether those separators survive when all four sizes vary independently. Its gamma polynomial has degree at most five, yet the exact computation needs at most 2,401 flat types regardless of block size.",
  "hypothesis": {
    "idea": "Free-expand the sum of three relabeled Vámos block rank functions. Choose three exceptional pairs e₁,e₂,e₃ of [4], allowing repetitions. Set ρ(∅)=0, ρ({i})=6, ρ({i,j})=9+#{k:eₖ={i,j}}, and ρ(A)=12 for |A|≥3. Use four blocks of independent sizes mᵢ≥6.",
    "why": "The exceptional-pair pattern controls which pairs of blocks have low joint rank, while the sizes control how often those blocks occur in flags. Varying both tests asymmetries absent from the doubled example. Six elements span their block, so a flat contains either the whole block or at most five of its elements.",
    "compute": "Enumerate exceptional-pair triples up to relabeling. For a count vector s use r(s)=min_{A⊆[4]}(ρ(A)+Σ_{i∉A}sᵢ); retain s as a flat exactly when every available one-element increment raises rank. Compute flag counts on these types with extension multiplicities ∏ᵢ binom(mᵢ−sᵢ,uᵢ−sᵢ). Screen the resulting gamma polynomials by exact square-free Sturm counts, testing both small sizes and widely separated sizes in inequivalent block orders. For any failure, independently solve QH*=Z on the same flats and report the exceptional pairs, sizes, expanded H*, and an exact count of its nonpositive zeros with multiplicity."
  }
}
