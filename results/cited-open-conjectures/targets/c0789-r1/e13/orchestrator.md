{
  "action": "deepen",
  "reason": "At s=15, a twisted order-20 pencil action gives an exhaustive eight-seed search. Its mandatory length-5 orbit has only 143 candidate seeds. The earlier order-15 and A₅ exclusions do not settle this action.",
  "hypothesis": {
    "idea": "Test a signable quotient on the pencil vertices ∞ and Aᵢ,Bᵢ,Cᵢ for i mod 5. Fix ∞, shift all indices by 1, and let h double indices while exchanging B and C. The generated group has order 20.",
    "why": "The neighbor pairs at ∞ have orbit lengths 5,10,10,10,10,20,20,20. The factor indexed by {B₀,C₀} is h-invariant. Its 4-cycle ∞–B₀–A₀–C₀–∞ is forced: ∞ and A₀ are the only fixed vertices, and {B₀,C₀} is the only length-2 orbit. The remaining vertices form three 4-cycles of h. Between any two cycles there are four invariant perfect matchings. After choosing at most two matchings incident with each cycle, its internal edges are uniquely determined by the residual degree. This gives exactly 1+12+18+48+64=143 seeds.",
    "compute": "Develop each seed into five factors. Reject any pair not sharing exactly two edges, then test the rectangle XOR equations on these factors and all pencil blocks. Signs may be identified under the order-5 shift by odd-order averaging, but not under h. Extend survivors through the four length-10 orbits before the three length-20 orbits, repeating both tests. For any completion, output the actual 242×242 lift N and verify all row and column sums are 16 and NNᵀ=15I+J−P for a fixed-point-free involution P."
  }
}
