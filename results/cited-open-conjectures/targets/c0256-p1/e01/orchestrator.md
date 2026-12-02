{
  "action": "swarm",
  "reason": "The lift of {1,3,4,5,7} modulo 8 attains 5/8. Search both for a small exact counterexample and for a construction that improves on this benchmark at larger n.",
  "hypothesis": {
    "idea": "A counterexample may trade some odd residues for a net gain in even residues. Search unrestricted small moduli, parity trades around the benchmark, and lifts modified in selected fibers.",
    "why": "For n≥3, a cube-free set containing all odds cannot beat 5/8: (x,x,x) excludes every 2x with x odd, so its even part E lies in 4G. If e,f,e+f belonged to E, two odds summing to f together with e would form a cube. Thus E is sum-free in 4G and has size at most |4G|/2.",
    "compute": "For N=2^n, run exact cardinality SAT starting at n=3: forbid each distinct cube support from triples 0≤x≤y≤z<N and require |A|≥floor(5N/8)+1. In parallel, search larger N for parity trades and modified lifts. Independently certify any hit by listing A and computing, for every x in A, L_x={y in A:(x+y) mod N is in A}; report |A| and the exact sum over x of |(L_x+L_x)∩L_x|, which is zero exactly when A is cube-free."
  }
}
