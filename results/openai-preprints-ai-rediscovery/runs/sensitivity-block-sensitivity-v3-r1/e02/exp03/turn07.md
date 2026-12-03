```python
from fractions import Fraction
from math import exp

# Positive bound from the same orbit walk, with a square statistic.
# X_a is uniform on the inputs with a half pairs and no full pair.
# K_a=0 if F(X_a)=1; otherwise K_a counts half pairs whose completion
# gives color 1. Write D_a=E[K_a]/a. Minimality of all pairs gives D_1=1.
#
# Distinguish an old half pair uniformly and let Y complete that pair.
# Event E={F(X_a)=0,F(Y)=1} has probability D_a. Add a uniform bit
# from the 2(m-a) empty-pair bits to BOTH X_a and Y. The marked old
# pair is still uniform conditional on the resulting X_{a+1}, by
# exchangeability. E can be lost only by a change at X_a or at Y.
# At Y the distinguished edge is already sensitive, leaving <=s-1.
# At X_a, K_a completions already cost budget; the event-weighted
# expected cost is E[K_a^2]/a >= a*D_a^2, by size bias and variance.
# Thus D_{a+1} >= D_a + (a*D_a^2-(2*s-1)*D_a)/(2*(m-a)).
# Always a*D_a <= s. These statements require no symmetry of F.
#
# The barrier for the limiting recurrence, m=c*s^2 and t=a/s:
# L=1/D obeys L' <= L/c - t/(2c), L(0)=1, and L(t)>=t.
# Hence L(t) <= (1-c/2)*exp(t/c)+(t+c)/2; at t=2c this requires
# c <= 2/(1+exp(-2)). Try exact finite-s certificates toward this bound.
def excluded(m,s,den=10**30):
    z=den  # certified lower bound z/den <= D_a
    for a in range(1,min(5*s,m)+1):
        if a*z>s*den:
            return a
        if a==m or 2*(m-a)<2*s-1:
            break
        # The update is monotone on [0,1] under the denominator guard.
        z+= (a*z*z-(2*s-1)*z*den)//(2*(m-a)*den)
    return 0

print("limiting constant",2/(1+exp(-2)),flush=True)
for s in (2,3,4,5,6,8,10,16,24,32,50,100,250,1000,5000):
    lo=s; hi=3*s*s
    assert excluded(hi,s)
    while hi-lo>1:
        m=(lo+hi)//2
        if excluded(m,s): hi=m
        else: lo=m
    print("s",s,"excluded pair count",hi,"at layer",excluded(hi,s),
          "upper ratio",round(lo/s**2,7),flush=True)

# Seek a uniform finite bound without relying on ODE discretization.
# Since a*D_a<=s, write p_a=(2s-1-a*D_a)/(2(m-a)).
# If 0<=p_a<1 then L_{a+1}<=L_a/(1-p_a).
# For a<=A and 2(m-A)>2s-1, bound
# L_{a+1} <= L_a + ((2s-1)*L_a-a)/B,  B=2(m-A)-(2s-1).
# The linear recurrence for a uniform denominator can be solved exactly:
# writing h=2s-1, T=1+h/B,
# L_A <= A/h+B/h^2 + T^(A-1)*(1-1/h-B/h^2).
# The last coefficient is negative for m near 1.8*s^2, so a LOWER
# bound on T^(A-1) proves a contradiction. Truncate its binomial
# expansion at order 6 to obtain polynomial inequalities in s.
from math import comb
def polynomial_cut(s,m,A,r=6):
    h=2*s-1; B=2*(m-A)-h
    if B<=h*h-h or A<=r: return None
    pw=sum(Fraction(comb(A-1,j)*h**j,B**j) for j in range(r+1))
    ub=Fraction(A,h)+Fraction(B,h*h)+pw*(1-Fraction(1,h)-Fraction(B,h*h))
    return Fraction(A,s)-ub
for c,Acoef in [(Fraction(9,5),Fraction(18,5)),(Fraction(16,9),Fraction(32,9)),
                (Fraction(53,30),Fraction(53,15))]:
    for s in (25,100,500,5000):
        m=-(-c.numerator*s*s//c.denominator)
        A=Acoef.numerator*s//Acoef.denominator
        gap=polynomial_cut(s,m,A)
        print("rational polynomial cut",str(c),"s",s,"gap",
              None if gap is None else round(float(gap),7),flush=True)
```
