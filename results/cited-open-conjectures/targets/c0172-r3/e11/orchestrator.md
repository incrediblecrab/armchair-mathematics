{
  "action": "deepen",
  "reason": "The first case beyond the outerplane-core result is a peeled core with exactly one vertex off its outer face. A bare wheel is not the critical test: its vertices already have core degree at least three. Outerplane attachments to the wheel introduce degree-two ears, and several ears can depend on the same rim vertex.",
  "hypothesis": {
    "idea": "Every disk with a simple chordless rim whose peeled core has exactly one vertex off its outer face has D*=0, for arbitrary hub degree and arbitrary outerplane attachments.",
    "why": "The hidden vertex and its cyclic link form a wheel. The rest of the core consists of outerplane pieces attached along link edges or at cut vertices. This gives a cyclic sequence of two-terminal pieces, with one additional global requirement: the hub must see three colors on the link.",
    "compute": "Adapt the outerplane excursion transfer to a decorated link edge. Fix the hub color by symmetry; retain the hub's seen-color mask and the colors and accumulated supplies at all live link and rim vertices. Keep a separate feasible-state relation for each realizable piece, so alternatives from different graphs cannot be mixed. Close these relations under attachment and cyclic composition, including runs where one rim vertex spans multiple link edges. Track link length up to the threshold of three and retain graph backpointers. If a legal cyclic closure is empty, reconstruct the disk and independently compute D* from its original open neighborhoods; otherwise certify the class by an exact fixed point."
  }
}
