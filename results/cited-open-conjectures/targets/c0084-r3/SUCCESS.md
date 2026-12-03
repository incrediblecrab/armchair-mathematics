Verifier confirmed a counterexample.

CONSTRUCTION:
Use the affine symmetric group of period 4: u(i+4)=u(i)+4, with window sum 10 and distinct residues modulo 4. Right s₁,s₂,s₃ swap adjacent window positions; s₀ swaps positions 0 and 1 periodically. Set J={s₁,s₂} (finite type A₂), x=[3,2,1,4], w=[6,4,−9,9], z=[3,0,1,6]. Both x and w have decreasing first three entries, exactly the condition for J-maximality. A right reflection (i,j,k), 1≤i<j≤4, replaces (uᵢ,uⱼ) by (uⱼ+4k,uᵢ−4k); its image is also a left reflection image, by conjugation. In particular z=x·(2,4,−1).

VERIFIER:
VERDICT:
{"refutes":true,"reason":"The interval contains a witness z with defect 1, but x and every upward reflection neighbor of x in M_J have defect 0. This refutes the stated implication for finite W_J, not the affine Grassmannian corollary: J omits two simple generators, not one.","certificate":"In affine type A3 with J={s1,s2}, x=[3,2,1,4] and w=[6,4,-9,9] are J-maximal because their first three entries decrease. Breadth-first search in the simple generators gives the reduced word (0,1,3,0,1,2,3,0,1,2,3,0,1,2) for w, so its length is 14. Its subword products give all 420 windows in [e,w]. Scanning those windows for right reflection images (equivalently left reflection images by conjugation) gives counts (2,2,2,3,2,3) at x and (2,2,2,3,3,3) at z=[3,0,1,6], in position-pair order 12,13,14,23,24,34. The witness z is in the ideal and equals x·(2,4,-1); its length is 4 versus 3 for x, so x<z≤w. Thus q_w(z)=15−14=1 and q_w(x)=14−14=0. Filtering the full neighbor list of x for greater length and decreasing first three entries leaves exactly [3,2,0,5], [4,2,1,3], [5,2,-1,4], [3,2,-4,9]. Their lengths are 4,4,6,10 respectively; their full-ideal degrees are all 14."}

