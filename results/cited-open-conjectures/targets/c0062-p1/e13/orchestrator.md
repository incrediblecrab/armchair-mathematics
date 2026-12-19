{
  "action": "deepen",
  "reason": "At degree 15, every four-row source has width at least four, so none of the 27 sources is covered by either completed block. Three new coefficient extractions suffice to test all 27 against all 176 targets for every k.",
  "hypothesis": {
    "idea": "Test whether any degree-15 four-row source has a negative normalized Hall–Littlewood P coefficient.",
    "why": "Write λ=(a,b,c,h), with 1≤h≤3, and let Y contain three variables. The determinant shift gives [w^h]Pλ(Y,w;q,t)=P_(a,b,c)(Y;q,t), with no lower powers of w. Thus each extraction isolates the sources with fourth part h once contributions with smaller fourth part are subtracted.",
    "compute": "For each μ, expand Qμ[(Y+w)/(1−q);t] through w³. At h=1,2,3, subtract the known smaller-fourth-part contributions by Macdonald branching, starting with the certified three-row block. Extract the residual P_(a,b,c)(Y;q,t) coefficient and multiply by c′λ(q,t) to recover Aλμ. Apply the finite-k division and large-k chamber tests. A negative Newton difference alone is not a witness: report a counterexample only after independently verifying an explicit negative [t^d]Aλμ(t^k,t)/(1−t)^15."
  }
}
