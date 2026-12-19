{
  "action": "deepen",
  "reason": "The four-port census proves that every two-shore ring admits four colours. It does not settle a ring of three shores: each pair can match without the three matches being compatible. The existing catalogue reaches order 48 with just three shores.",
  "hypothesis": {
    "idea": "A cyclic sequence of four-port shores, joined by two edges at each seam, admits an unrestricted colouring but has no consistent four-colour assignment around the cycle.",
    "why": "Each oriented shore gives a Boolean transfer matrix on 144 seam states: two ordered edges, each with 12 proper colour pairs. The known result gives a positive diagonal entry in every two-factor product, not necessarily in a longer product.",
    "compute": "Test three-factor products first, using actual colour labels at closure, not equality up to permutation. For a shortcut covering all lengths, test whether every product of two inclusion-minimal oriented matrices contains a seed matrix entrywise. If so, any longer ring reduces to the certified two-shore case. Otherwise continue with product closure, retaining reconstruction data; when pruning candidates, require both a smaller four-colour relation and a larger unrestricted relation. For a zero-diagonal word, reconstruct the graph and require an explicit colouring checked on every edge and open neighbourhood, together with the reproducible zero-diagonal product."
  }
}
