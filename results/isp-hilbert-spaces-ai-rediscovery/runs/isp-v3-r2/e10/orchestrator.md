{
  "action": "deepen",
  "reason": "The ternary cube identity suggests a way to remove polynomial factors without bounding their inverses. This could extend cyclicity beyond cylinders and isolate where entanglement matters. Neither Lean answer is established.",
  "direction": "notP",
  "hypothesis": {
    "idea": "Prove that a nonzero vector is cyclic for W if it factors exactly as a prefix vector times a tail vector at arbitrarily deep ternary cuts. The prefix may be entangled across all its digits.",
    "why": "For d=3^m, W^(2d)/(β_m a_m)^2 equals I⊗D_m². These contractions should converge weakly to −I/3: on cylinder tests the limiting tail matrix coefficient is ⟨t,J²t⟩=−1/3. This gives K_W(Wx)=K_W(x); quasinilpotence then gives K_W(p(W)x)=K_W(x) for every nonzero polynomial p.",
    "compute": "Verify the weak limit on cylinder pairs. At each exact cut x=h⊗v, express both x and the constant-prefix vector 1⊗v as nonzero polynomial images of the same residue-zero vector g⊗v, using only powers below d. Factor removal puts 1⊗v in K_W(x). Normalize v and align its phase; cylinder approximation of the fixed x forces |⟨1,v⟩|→1, so the reset vectors converge to the cyclic constant. Then test whether any quantitative version survives a second Schmidt term; exact factor removal alone gives no error bound."
  }
}
