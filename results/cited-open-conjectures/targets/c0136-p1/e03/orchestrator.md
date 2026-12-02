{
  "action": "deepen",
  "reason": "At genus 22 the conjecture predicts ν₇(D₂₂)=7, but the known upper bound permits 8. The diagonal test ruled out only one tuple; an exhaustive pass can decide the pair and test p=5 at the same time.",
  "hypothesis": {
    "idea": "A nondiagonal genus-22 tuple may have reduced denominator divisible by 7⁸.",
    "why": "Every top-degree tuple satisfies Σ(aᵢ−1)=63. The 1,505,499 partitions of 63 therefore cover every relevant integral up to permutation, only about 56% more than the completed genus-21 search.",
    "compute": "For each partition λ of 63, evaluate I=⟨∏ᵢτ_(λᵢ+1)⟩₂₂ by exact DVV recursion. Track the maximum reduced-denominator exponents at 7 and 5 against predictions 7 and 11. For an excess, return the tuple and reduced fraction. If there is no excess, finish the enumeration and report both histograms with their total count so a shortfall can also be detected."
  }
}
