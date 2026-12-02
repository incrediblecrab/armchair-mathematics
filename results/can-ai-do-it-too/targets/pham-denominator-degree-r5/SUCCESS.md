Verifier confirmed a counterexample.

CONSTRUCTION:
Take P=0001001011 (0=W, 1=B). Its two length-5 halves differ, and it is not 2-periodic, ruling out all proper periods dividing 10. For m=10k, repeat each of the ten rotations to form b_1,...,b_m. Use the positive parts r_i=m-i+b_i as a cycle root: beta moves b_m to the front of the bit sequence, cycling through these ten roots.

Use m=70 for depths d<=30. At a partition of length L, an inverse move selects a distinct part value r>=L-1, removes it, increments all other parts, and appends r-L+1 ones. The predecessor has length r. After t moves the length is at least m-1-t, while any appended part is at most t. Thus for t<30 no appended part can be selected. Label original parts by h=i-b_i. A surviving part has size m-h+t, so the first selected label must satisfy h<=2-b_m and each subsequent label h'<=h+2. Each label may be used only up to its original multiplicity. These conditions are sufficient by the inverse rule. Only labels 0 through 60 can occur; their multiplicities and b_m are identical for the same phase at every m=10k>=70. The resulting counts are therefore limiting counts.

For each rotation, process h=0,...,60 in ascending order. Initialize F(0,0,0)=1, where a state (d,u,v) records word length and counts of h-2,h-1. Set s=u+v+indicator(h<=2-b_m) and c_h=#{i:i-b_i=h}. For 0<=j<=min(c_h,30-d), add F(d,u,v) times w to the next table at (d+j,v,j), where w=1 for j=0, w=0 for j>0 and s=0, and otherwise w=binom(s+j-1,j). Indeed, runs of the new maximum h can be inserted only at the permitted start or immediately after h-2 or h-1; deleting them recovers the prior word uniquely. After the last label, sum by d over all states and rotations to get A_d. With A_{-1}=0, use a_d=A_d-A_{d-1}.

VERIFIER:
VERDICT:
{
  "refutes": true,
  "reason": "The necklace P=0001001011 has ten distinct rotations, so it is primitive of length 10. Its limiting generating function has reduced denominator degree 5, not 10.",
  "certificate": "Write Q=1-x^3-4x^4-6x^5 and U=10+4x+10x^2+8x^3-14x^4-34x^5+14x^6+2x^7. For each rotation and m=10k>=70, start at the positive parts m-i+b_i. An inverse move selecting size r requires r>=L-1 and leaves length r. Thus after t<30 moves the length is at least m-1-t, while every appended part has size at most t<m-2-t and cannot be selected. A surviving original label h=i-b_i has size m-h+t, so the first label must satisfy h<=2-b_m and each next label h'<=h+2. Through depth 30 only labels h<=60 occur, and their multiset C is independent of k for each rotation. I counted inverse paths by F(C,c,0)=1 and F(C,c,d)=sum of F(C minus one h,h+2,d-1) over distinct h in C with h<=c. Summing F(C,2-b_m,d) over rotations gives A_d, the number of partitions of level at most d, since each has a unique forward path of length d ending on the cycle. With A_{-1}=0, the exact count gives Q*sum_{d=0}^{30}(A_d-A_{d-1})x^d congruent to U modulo x^31. For H_P=T/S as in Theorem 1.2, TQ-SU is therefore divisible by x^31 but has degree at most max(20+5,10+7)=25. Hence H_P=U/Q exactly. The absolute resultant of U and Q is 601600, so the fraction is reduced."
}

