{
  "action": "extremes",
  "reason": "The equality case is an exceptional parabolic action. A twisted-Weyl-group sieve can rank the remaining exceptional parabolics by their limiting derangement proportions and test the smallest fields separately, without TomLib.",
  "hypothesis": {
    "idea": "Test whether an unexamined exceptional parabolic falls below 89/325, starting with both parabolics of ³D₄(2) and the four of ²E₆(2).",
    "why": "For a Frobenius-stable parabolic type J, a regular semisimple element of torus type wF fixes a parabolic exactly when wF fixes a coset in W/W_J. Counting such cosets detects the effect of twisting rather than assuming the split calculation carries over.",
    "compute": "For each type J compute the fraction of w in W for which wF fixes no coset; this is the large-q limit. At q=2, sum |T_reg|/(|T|·|C_W(wF)|) over the fixed-point-free torus types for an exact lower bound. If it is at most 89/325, finish the count in the simply connected cover: sum |C(s)|_p²/|C(s)| over semisimple classes s meeting no conjugate of the parabolic. Report the explicit action and exact fraction for any strict failure; a low regular-semisimple subtotal alone is not a counterexample."
  }
}
