{
  "action": "synth",
  "reason": "The reported 19-adic data suggest a stronger exclusion: the sextuple S={0,1,12,22,51,53} itself cannot occur in a winner. Its only admissible finite residue is x=4 mod 19, and 4≡−53 mod 19. Thus the relevant disk already contains the rational branch point (−53,0); the seventh index 56 is unnecessary.",
  "hypothesis": {
    "idea": "Use branch points as well as infinities to exclude individual slope residues. At a fixed prime, combine exclusions from different sextuples in the same mask: every sextuple must admit the same slope x=a/q.",
    "why": "For the reported annihilator (u+x)dx/y, u≡18 mod 19, so u+x≡3 at the branch point. Since the branch is simple, dx/y is a unit differential there. If the rank and annihilator are verified, the disk contains no other rational point. The exact slope x=−53 gives a zero term and cannot win; the two infinity disks likewise contain only their known infinities.",
    "compute": "First independently verify the rank bound, the annihilator modulo 19, and the finite-residue enumeration for S. Then, for each verified sextuple placement and good odd prime, record which branch and infinity disks it rules out for a winner. For each surviving mask, intersect the remaining slope residues across its sextuples at that same prime, in the original index coordinates. Report newly excluded masks with a prime and a witness sextuple for each eliminated residue; do not restrict to masks sharing ten benchmark hits."
  }
}
