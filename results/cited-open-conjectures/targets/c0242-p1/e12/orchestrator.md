{
  "action": "deepen",
  "reason": "At n=8197, the two known tail seeds also force the central six bits to have period two. This gives an unrestricted search only eight joint tail-and-center assignments before the prime sieve.",
  "hypothesis": {
    "idea": "Test whether the two order-8196 strides and the reflected-pair sieve eliminate every nonconstant profile at n=8197. Do not assume reflection symmetry.",
    "why": "Modulo 4, (1−z)^8192 ≡ 1+2z^4096+z^8192. Multiply by (1−z)^2. In each order-8194 window h=0,1,2,3, the two endpoint contributions cancel exactly: the aligned tails are both (0,t,0,t,0,t,0), and the right contribution starts one position later in that pattern. The remaining congruence is 2(F(4096+h)+F(4098+h)) ≡ 0 mod 4, forcing equality of those Boolean bits.",
    "compute": "Enumerate t and the two central bits. Enforce the allowed order-8196 masks at shifts 0 and 1 modulo 683, and the order-8197 stride palindrome modulo 1171. Carry these constraints through the odd-n X,Y prefix join. At p=4099 require ΣY_k=0 exactly, since Y_0=0 and |ΣY_k|<4099. For each nonconstant survivor reconstruct F and compute all four integer S_h; report a counterexample only if all vanish, with its degree given by the highest nonzero forward difference."
  }
}
