{
  "action": "deepen",
  "reason": "The evidence favors positivity. Rather than exhaust one more width, test a family in which the number of turns grows independently of the shifted core. Every turn admits an exact counting recurrence, so irregular tails are as accessible as straight ones.",
  "hypothesis": {
    "idea": "A northeast ribbon attached to the top-right cell of a connected shifted core may produce a negative slope even when straight attachments do not. Start with (4,3,1)/(2) and (5,4,2,1)/(2), and vary the entire word of north and east steps.",
    "why": "Each word gives a valid shifted skew shape: translate the core by (h,h), where h is the number of north steps, then draw the path. An east step puts the new entry weakly above the preceding entry in value; a north step puts it weakly below. Irregular words therefore test compositions of two different summation operators, not just longer arms.",
    "compute": "For each integer t, let v(a) count core fillings by 1,…,t with endpoint entry a. An east step gives v_new(b)=Σ_{a≤b}v(a); a north step gives v_new(b)=Σ_{a≥b}v(a). Share prefixes to exhaust all words through length 14, then test longer words with unequal run lengths. For an n-cell result set P(j)=Σ_b v(b) at t=j and compute its slope exactly as Σ_{j=1}^n (−1)^{j−1} binom(n,j)P(j)/j. For any negative value, recover λ and μ from the row endpoints and independently certify the slope from strict-chain counts."
  }
}
