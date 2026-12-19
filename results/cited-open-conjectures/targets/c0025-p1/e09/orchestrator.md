{
  "action": "deepen",
  "reason": "Test the first odd-field case of a family whose Weyl-group derangement proportion is only 1/3. The known F₄(2) result does not settle F₄(3), where the stabilizer has a useful description as an involution centralizer.",
  "hypothesis": {
    "idea": "Test G = F₄(3) on the conjugacy class of an involution t with H = C_G(t) ≅ Spin₉(3).",
    "why": "An element g fixes a point exactly when C_G(g) contains a G-conjugate of t. This gives an exact test without constructing the coset action or assuming a class fusion for H.",
    "compute": "Enumerate the 81 semisimple classes s from the F₄ root datum. Put C = C_G(s). If C contains no conjugate of t, add the entire derangement contribution |C|₃²/|C|. For each remaining s, enumerate the unipotent C-classes u: add 1/|C_C(u)| exactly when C_C(u) contains no involution of the specified G-class, retaining disconnected centralizers. A subtotal ≥ 89/325 excludes the action; to certify a violation, finish every class and verify that the unrestricted weights sum to 1."
  }
}
