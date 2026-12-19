Verifier confirmed a counterexample.

CONSTRUCTION:
For the all-length, odd-prime-exponent reading only: take n=38 and write [a|b] for two concatenated 19-bit unsigned integers, most significant bit first, padded with leading zeros. Take x=[1|1]=(0^18 1)^2 and y=[3|3]=(0^17 11)^2.

VERIFIER:
VERDICT:
{
  "refutes": true,
  "reason": "The pair refutes the all-length reading that exempts only odd prime repetition exponents. The predecessor x has weight 2, so any repetition exponent must divide 2. It is the square of a primitive word of weight 1, however, so it is exempt if “powers of odd primes” means powers of odd-weight primitive words. Since 38 is composite, this does not refute Conjecture 1.",
  "certificate": "Using 19-bit halves, x=[1|1] and y=[3|3]. Computing prefix-parity ranks over all 38 rotations gives minima 1048574 and 1048578, respectively, each attained exactly at shifts 0 and 19. The three intervening BRGC words are [1|0], [3|0], [3|1]; rotating each by 19 gives earlier ranks 1, 2, 1048573, respectively. Thus x and y are consecutive first occurrences in D_38. Their weights are 2 and 4, and the displayed words differ in exactly two bits, so their minimum rotational distance is 2. The count cross-check depends on whether constants are included: at thresholds 1048575, 1048578, 1048579, the counts of words whose minimum rotation rank meets the threshold are 274857984018, 274857984018, 274857983999. Excluding the surviving constant 1^38 gives exactly the three claimed counts."
}

