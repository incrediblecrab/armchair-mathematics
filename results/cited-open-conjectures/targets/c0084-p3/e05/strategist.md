[
  {
    "idea": "Split the simple-left detector in the D₅ near miss by inserting signed-permutation coordinates in D₆ and D₇.",
    "why": "A simple left ascent preserves every right descent of x, so enlarging J cannot hide the logged detector s₃x while it remains simple. Splitting the consecutive values 3 and 4 turns its label into a nonsimple reflection. There is a concrete descent loss: insert +4 first in x and last in w after shifting absolute values ≥4 up by one. Then s₁ is a common right descent of the new endpoints but not of the reflected start.",
    "compute": "Use adjacent swaps and the signed swap of the last two positions as Dₙ generators. The logged words give X=[3,2,1,-4,-5] and W=[-2,-4,1,-3,-5]. For k=1,2, shift absolute values ≥4 up by k and insert +4,…,+(3+k) in arbitrary positions and orders, independently in X and W. This gives 36 and 1,764 pairs before testing x≤w. Cache each distinct top's subword ideal. Set J=D_R(x)∩D_R(w) and count full degrees with all 30 or 42 reflections, including noncovers.",
    "progress_signal": "First check whether the split detector is still below w and positive at a zero-defect start; descent loss alone is not progress. A certificate is a positive rejected neighbor z together with d_w(x)=ℓ(w) and the complete list of eligible upward neighbors, each of degree ℓ(w)."
  },
  {
    "idea": "Test the five E₆ tops obtained by removing an entire A₂ braid from the longest element: w=w₀sᵢsⱼsᵢ for each Dynkin edge i–j.",
    "why": "Unlike commuting omissions, this obstruction depends on alternation, not support. A word can contain both generators and still miss the braid. This changes which reflections leave the interval, while keeping the complement cheap enough to test every start and every admissible parabolic.",
    "compute": "Cache one reduced word per E₆ element. For g=w₀v, retain only i and j in that word: v≤w exactly when the result contains iji or jij as a subsequence, by order reversal and the subword criterion. Since ℓ(w)=33, q_w(v)=3−#{t:tv lies outside I_w}, using all 36 reflections. For every zero start, list all positive upward neighbors and test their right descents against J=D_R(x)∩D_R(w).",
    "progress_signal": "A nonempty positive-neighbor list with no J-maximal member gives an explicit witness z from that list. Conversely, if every nonempty list has a survivor, Corollary 1.3 rules out a missed distant witness when the list is empty; that settles these five tops for every J."
  },
  {
    "idea": "Compare spherical tops in affine G₂ with the tops one finite simple reflection below them, keeping the full finite G₂ parabolic.",
    "why": "This tests whether cutting a spherical interval on one side removes its last eligible detector while leaving a positive witness elsewhere. The six root directions make full degrees inexpensive, and a reflected lattice point can remain in the interval even when the reflection does not connect the two maximal representatives.",
    "compute": "Let J={1,2} be the finite nodes, λ=aω₁∨+bω₂∨ with 0≤a,b≤3 and a+b>0, and h=max(W_J t_λ W_J). Test w=h,s₁h,s₂h that belong to M_J. Enumerate I_w by subwords and record its translation coordinates A_w and their maximal lifts x_η. Exactly d_w(x_η)=6+#{(α,k): α a positive finite root, k a nonzero integer, η+kα∨∈A_w}: six reflections stay in the coset and each listed displacement has a unique affine reflection r. Count an eligible upward edge only if r x_η equals the maximal lift at its destination and increases length.",
    "progress_signal": "For each zero start, find a positive maximal lift above it by Bruhat comparison, not just a positive point in A_w. Compare survivor counts before and after the cut, recomputing degrees for each top. Zero survivors with a comparable positive lift warrants a certificate of reduced words and full degrees for x, the witness, and every eligible neighbor."
  }
]
