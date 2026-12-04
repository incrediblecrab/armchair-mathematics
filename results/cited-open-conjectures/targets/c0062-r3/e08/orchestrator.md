{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. Hook targets offer a way to test much larger sources: one horizontal-strip sum gives every hook coordinate, including interior coefficients that edge scans miss.",
  "hypothesis": {
    "idea": "Test whether alternating partial sums for hook targets can turn negative when the source has two distinct row lengths. Use λ=((2m)^a,m^c) and test all dominated hooks μ=(n−b,1^b), not just one hook per source.",
    "why": "The proposed extraction identity is F_{λ,(n−b,1^b)}=(t;t)_b (−1)^b [u^b](J_λ[1−u/(1−t);q,t]/(1−u)), with plethystic brackets and ordinary division by 1−u. Branching off the single letter 1 leaves J_ν[−u/(1−t)]=(−u)^|ν| q^{n(ν′)}. This family has only (m+1)^2 interlacing ν, independent of the row multiplicities a,c.",
    "compute": "First derive the extraction identity from the Hall–Littlewood creation operator for Q′_{(n−b,1^b)} and compare against existing F through size 13. Then scan m=3,…,8, a,c∈{1,2,4}, k∈{2,3,m,m+1}, testing the full degree range after normalization. A negative partial summand does not count: independently reproduce any negative [t^d]C_k by Pieri inversion."
  }
}
