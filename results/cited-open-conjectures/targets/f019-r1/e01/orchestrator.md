{
  "action": "deepen",
  "reason": "An explicit type A5 candidate has an exact strict valley. Verify this witness directly rather than broadening the search.",
  "hypothesis": {
    "idea": "Use the octagon seed (a,b,c,d,e)=(p04,p13,p14,p46,p06) and the cluster monomial p27^2 p35^2000. The diagonals 27 and 35 are nested, hence compatible. Fix the exponents of (a,b,d,e) at (-1820,98,-1900,1818). Let R0,R1,R2 be the coefficients at c-exponents -102,-101,-100, respectively.",
    "why": "The exact ratios are R0/R1 = 8262/8004 > 1 and R2/R1 = 2002/(202·82) + (1820+100/101)/2001 > 1. The latter summands exceed 12/100 and 90/100, respectively. Thus the middle coefficient is strictly smaller than both neighbors on a single slice.",
    "compute": "Ptolemy gives p35=F/(acd) and p27=G/(abce), with S=1+ab, F=dS+c(a+e), G=(S+c)(a+d)+ce(1+c). In the numerator substitute d→cd and set H=dS+a+e. Then F→cH and G→aS+cH+c²(d+e). Consequently Rt=[a^182 b^100 d^100 e^1820 c^t] H^2000(aS+cH+c²(d+e))² for t=0,1,2. Extract these by the binomial theorem; in particular R1=202·binom(2001,100)·binom(1901,1820)>0. To check the slice translation, undoing d→cd subtracts 100 from the numerator c-exponent 2000+t, and the Laurent denominator is a^2002 b² c^2002 d^2000 e²."
  }
}
