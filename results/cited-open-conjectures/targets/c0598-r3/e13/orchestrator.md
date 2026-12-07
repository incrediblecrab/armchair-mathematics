{
  "action": "deepen",
  "reason": "The unfinished degree-nine census has a small target independent of its inherited types: a residual vertex of internal degree at least seven leaves at most six vertices outside two guards’ closed neighborhoods. At most one of their components can resist the third cop.",
  "hypothesis": {
    "idea": "Exclude the remaining order-24, Δ=9 high-internal-degree cases by rooting directly at the two guards and allowing either guard to leave when the robber has no safe exit.",
    "why": "Take h of degree nine, R=G−N[h], and u in R with d=deg_R(u)≥7. Then W=R−N_R[u] has 13−d≤6 vertices. With h and u parked, the robber cannot switch components of W safely. A component resisting one cop needs at least four vertices, so there is at most one such component Q. For every initial third-cop placement z, genuine evasion must therefore start in the same Q.",
    "compute": "For d=7,8,9 enumerate W up to isomorphism, discarding cases with no resistant Q. Complete the blocks N(h), N_R(u), and W subject to Δ=9 and induced-P6 exclusion, without assuming a residual parent. For pruning, compute evasion inside Q with any safe step out counted as an immediate robber win. Allow all legal triple moves, including guard departures: if the new cops threaten every exit adjacent to the current robber, a safe reply inside Q is mandatory. Reject if any start (h,u,z) loses this relaxed game. For any survivor, retain its adjacency data and check P6-freeness and unrestricted three-cop evasion exactly; surviving the relaxation is not a certificate."
  }
}
