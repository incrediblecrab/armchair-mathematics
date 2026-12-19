{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. A denominator-7 rotation argument could rule out an entire class of squarefree targets beyond the search cutoff, rather than testing another finite sample.",
  "hypothesis": {
    "idea": "Every target t=20n+2 with Legendre symbol (−t/7)=1 is represented by u²+v²+25w².",
    "why": "If t were omitted, every three-square vector v of norm t would satisfy v≡2b mod 5 for some sign vector b. The two rotations about the axis b should then both be integral at v and preserve its residue. Iterating one would force a periodic orbit on the finite integer sphere. But the rotation has cosine 1/7 and infinite order, so periodicity forces v onto its axis, giving t=3m², impossible modulo 4.",
    "compute": "For each e∈{−1,1}³ use R_e(v)=(v+2e(e·v)+4e×v)/7. Enumerate v mod 7 to verify that exactly two R_e(v) are integral whenever (−v·v/7)=1. Independently enumerate v=2b mod 5 to verify that only e=±b avoid producing a zero coordinate, and that both fix 2b mod 5. Under omission these must be the two integral choices at every iterate, proving the claim. If verified, restrict subsequent searches to (−t/7)∈{0,−1}."
  }
}
