{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. A large-gap argument could exclude all n beyond an explicit cutoff for every m, without relying on the unverified low-column tail.",
  "hypothesis": {
    "idea": "Every interior coefficient is positive for n≥C m^(3/2) log(2m), with an explicit universal C. For such gaps, one positive split should dominate all negative splits combined.",
    "why": "Set v=m−1, w=n and J=ceil(2√m). For w≥4m and j≥J, the branching lower bound gives L(w,j)≥2m, whereas L(v,i)≤2v−1. Thus negative splits require j<J. If d>v+J, none can occur. Otherwise take h=min(d−1,J) and i=d−h. This split gains at least A(w,h): either h=J, or i=1 and L(v,1)=1. Every losing split has j<h, so their total loss is at most 2v·v!·(h−1)^(2w).",
    "compute": "Use the hook formula on the balanced h-row partition of w to prove A(w,h)≥h^(2w)/(w+h)^((h−1)(h+2)). It then suffices to show J^(2w)>2v·v!·(J−1)^(2w)·(w+J)^((J−1)(J+2)). Derive an explicit cutoff of the claimed order and prove the inequality persists above it. Check d=2 and d=m+n separately: these are equalities, not strict gains."
  }
}
