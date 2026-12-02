{
  "action": "extremes",
  "reason": "The small-field searches leave a different route open: a large-field counterexample could be detected by an exact Weyl-group calculation before choosing a field size. This tests whole families rather than another isolated stabilizer.",
  "hypothesis": {
    "idea": "Test exceptional groups acting on cosets of proper connected maximal-rank subgroups, including twisted forms. Look for a single subgroup whose rational torus types cover more than 236/325 of the Weyl-group mass.",
    "why": "A regular semisimple element lies in a unique maximal torus. If that torus is conjugate into the stabilizer, the element fixes a coset. As q grows, the regular proportion in each torus tends to one, so Weyl mass strictly above 236/325 predicts a finite counterexample.",
    "compute": "Start with triality D4, F4 and both forms of E6, then E7 and E8. For each rational subgroup embedding separately, sum 1/|C_W(wF)| over the Weyl classes of its torus types; do not pool distinct rational forms. For the highest scores, choose explicit admissible q and replace each summand by |T_reg|/(|T|·|C_W(wF)|), counting T_reg by excluding the root kernels in T. Work in the simply connected cover and project the stabilizer to the simple quotient. An exact sum above 236/325 certifies a violation without any assumption about nonregular elements."
  }
}
