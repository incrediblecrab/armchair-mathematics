{
  "action": "deepen",
  "reason": "Test 25 points at n=12. The earlier n=12 exclusions assume special row or pair structure. A CRT search can drop those assumptions, and the noninvertible coefficients modulo 4 provide an exact pruning rule.",
  "hypothesis": {
    "idea": "Search for a 25-point avoiding set in F₃² × C₄², retaining the relative orientations of all occupied fibers.",
    "why": "Write each fiber as Aᵢ+tᵢ with tᵢ=uᵢ+2vᵢ, where uᵢ and vᵢ are two-bit vectors. Once the low bits uᵢ are fixed, a count pattern j depends on the high bits only through the XOR of vᵢ over indices with odd jᵢ. Patterns with the same odd-index set therefore constrain the same four-valued variable.",
    "compute": "Precompute restricted sumsets Σⱼ(A) for all 65,536 subsets of C₄². For each oriented 25-point shape tuple, enumerate patterns with 0≤jᵢ≤|Aᵢ|, Σjᵢ=12 and Σjᵢi=0 in F₃². Discard the tuple if any Sⱼ=ΣᵢΣⱼᵢ(Aᵢ) fills C₄². Otherwise fix one translation to zero and branch on the low bits. For each pattern retain only XOR values z satisfying −Σjᵢuᵢ−2z∉Sⱼ. Intersect these masks by odd-index set, then solve the surviving XOR constraints jointly. Convert any solution to 25 explicit points modulo 12 and independently compute D₁₂(0); only an exact count of zero certifies a counterexample."
  }
}
