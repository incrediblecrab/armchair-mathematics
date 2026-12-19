{
  "action": "extremes",
  "reason": "The fixed-suffix certificate covers billions of prefixes but only one row at one size. Fixing the row defect instead makes it possible to test infinitely many sizes exactly, including profiles where several unequal blocks grow together.",
  "hypothesis": {
    "idea": "Test whether two roots collide in the rows i=floor(N/2)−d, starting with d=4,6,8, for M=(2k+1,1,6k+2,2,4k+1), k≥1, and its reversal. These orders distinguish a large block acting on a short prefix from the same block acting on an already large prefix.",
    "why": "Only total y,z degree at most 2(d+(N mod 2)) can contribute, since insertion never lowers that degree. After setting x=1, the truncated equations give B=(y+uAz)/(1−u²A²), C=(z+uAy)/(1−u²A²), with A=1+uBC. Thus each retained coefficient has poles only at u=±1. Block coefficients are eventually polynomial on each parity, and these profiles fix every block parity.",
    "compute": "Derive the row coefficients as exact polynomials in k, using homogeneity to recover each incoming x-exponent and handling the finite initial exceptions directly. Isolate the real zeros of the gamma polynomial's leading coefficient and square-free discriminant in k. Test one integer per resulting interval that contains integers, plus every exceptional integer. For any failure, reconstruct the explicit P_i and give a whole-line Sturm count for its square-free part strictly below its degree."
  }
}
