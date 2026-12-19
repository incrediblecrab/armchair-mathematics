{
  "action": "deepen",
  "reason": "Order 25 is the smallest size not ruled out. Every tree of this order has a unique centroid, so one exhaustive search covers all shapes.",
  "hypothesis": {
    "idea": "Two distinct order-25 centroid encodings give the same stable principal specialization.",
    "why": "Each encoding is an unordered multiset of rooted limb types with total order 24 and maximum limb order 12. Distinct canonical encodings therefore certify nonisomorphism.",
    "compute": "Enumerate all 104,636,890 encodings. Check that D_25(3) and D_25(9) are nonzero modulo 998244353, then sieve at q=3 and split ties at q=9. For each surviving pair, compute the exact stable coefficients at weights 0 through 300. Agreement certifies equality because D_25(0)=1 and deg(D_25 S_T)≤300. Return both encodings and their common exact numerator for any collision; if none survives, exclude order 25."
  }
}
