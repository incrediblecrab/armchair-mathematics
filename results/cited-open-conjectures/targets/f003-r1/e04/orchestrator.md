{
  "action": "deepen",
  "reason": "A uniform exclusion of prime-order twists would settle every factor-cycle length for those twists. The length-one lifting lemma makes this more useful than testing another list of short cycles.",
  "hypothesis": {
    "idea": "For every nonabelian finite simple group T and every automorphism α of prime order p, the conjugacy quandle α^T is not latin.",
    "why": "When p divides |T|, put J=Inn(T)⟨α⟩. Latinity would forbid a distinct conjugate commuting with α. In a Sylow p-subgroup P containing α, the normalizer condition applied to C_P(α) then forces α into Z(P), where it is weakly closed. The Z_p^*-theorem would make α central modulo O_{p'}(J), but this normal subgroup is trivial: it intersects T trivially and hence centralizes T. This leaves only coprime automorphisms.",
    "compute": "Verify the precise Z_p^*-theorem hypotheses, then reduce coprime prime-order automorphisms to field representatives. For each Lie type seek an α-stable additive root subgroup u(z) and exhibit nonzero u(s) fixed by α that is T-conjugate to u(z−α(z)) in Dα. For an ordinary root subgroup, coroots scale parameters by squares, and an odd-degree field extension has representatives of every nonzero square class in its base field. Check twisted types, especially Suzuki and Ree, rather than assuming the same scaling law. Each successful intersection is an exact length-one collision certificate and lifts to all cycle lengths; report any uncovered family explicitly."
  }
}
