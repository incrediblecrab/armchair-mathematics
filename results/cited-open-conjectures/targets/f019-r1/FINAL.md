SUCCESS: 1 epochs, 1 sandbox runs.

LOG:
Type A5 fails slice-wise unimodality. The report gives a strict valley at three consecutive exponents in one fixed slice, independent of how Definition 3.2 orders the mode quantifier. This refutes the assertion over ranks {4,5,6}; it does not settle A4 or A6 individually.

Exact check: In the octagon seed (a,b,c,d,e)=(p04,p13,p14,p46,p06), put S=1+ab. Ptolemy with unit boundary edges gives p35=(dS+c(a+e))/(acd) and p27=((S+c)(a+d)+ce(1+c))/(abce). The diagonals 27 and 35 do not cross. For M=p27^2 p35^2000 the common denominator is a^2002 b^2 c^2002 d^2000 e^2. The three claimed coefficients R_t (t=0,1,2) therefore require numerator exponents (182,100,1900+t,100,1820), in seed order.

Substituting d→cd shifts the required c-degree by exactly 100. With H=dS+a+e, the numerator becomes c^2000 H^2000 (aS+cH+c^2(d+e))^2. Thus R_0,R_1,R_2 are the coefficients of a^182 b^100 d^100 e^1820 in a^2 S^2 H^2000, 2aS H^2001, and H^2002+2aS(d+e)H^2000, respectively. Using [d^D e^E]H^m=binom(m,D)binom(m-D,E)S^D a^(m-D-E), set U=binom(2001,100)binom(1901,1820). Direct extraction gives R_0/U=81·binom(102,100)/2001, R_1/U=202, and R_2/U=2002/82+2(100+1820·101)/2001. Both neighbors strictly exceed R_1, so this slice also violates log-concavity.

Prior evidence and limits: The earlier A5 row for p27 p35^24 was decreasing: its log-concavity failure alone did not refute unimodality. The reported A7 slice proportional to (27,26,27) was a strict valley but outside the target ranks. The A4 screen found neither a log-concavity failure nor an internal zero across four seed classes, but bounded the dominant power by 60, the other powers by 3, and omitted four-factor supports. It was not a proof. Fan seeds are covered by the cited positive result.

Next directions: For A4, prioritize non-fan seeds and use exact low-degree extraction, as above, to test highly unequal powers beyond the screen without expanding the whole product. For A6, try adjoining an ear to the octagon. The former boundary edge then becomes a seed variable: one must retain its exponent and find a valley at a single fixed value. Setting it to 1 merely sums slices and does not transfer the certificate.
