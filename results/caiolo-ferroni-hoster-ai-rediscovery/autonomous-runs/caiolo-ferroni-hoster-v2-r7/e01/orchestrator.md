{
  "action": "swarm",
  "reason": "Rank 5 offers a cheap exact test using only three integers per matroid. Run it across structurally different families while a separate search checks higher ranks, so a negative rank-5 result does not bottleneck the investigation.",
  "hypothesis": {
    "idea": "Look for a rank-5 matroid with unusually many rank-2-flat-in-hyperplane incidences relative to its Möbius statistics. Prioritize nested matroids with unequal block sizes, truncations of direct sums, and graphic matroids with dense and sparse blocks.",
    "why": "Write m(F,G)=|mu(F,G)| and M=m(0,1). In rank 5 the gamma form is H*(x)=M(1+x)^4+A*x*(1+x)^2+B*x^2. The definitions give A=sum_{1<=rk(F)<=3} m(0,F)m(F,1)-3M and B=1-f2-f4+f24, where fi counts rank-i flats and f24 counts incident rank-(2,4) pairs. Thus A^2<4MB certifies nonreal zeros using integer arithmetic alone; A<0 or B<0 also rules out all zeros being nonpositive real.",
    "compute": "Sweep the rank-5 families for these inequalities. In parallel, test higher-rank nested, graphic, and representable examples by exact polynomial recurrence and square-free Sturm counting. For any hit, retain the explicit matroid and independently recompute its polynomial via H*(F,F)=1 and H*(F,G)=sum_{F<T<=G} bar_k(F,T) H*(T,G), with k=(chi^rev)^sgn."
  }
}
