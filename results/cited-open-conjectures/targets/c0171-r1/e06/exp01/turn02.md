```python
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

S = 10**12
@lru_cache(None)
def lo(x):
    x = F(x)
    return F(isqrt((x.numerator*S*S)//x.denominator), S)
def hi(x):
    a = lo(x)
    return a if a*a == x else a+F(1,S)

# On a block edge, one endpoint must have a neighbor of strictly
# smaller degree than the opposite endpoint. Otherwise deleting the
# nonbridge saves more than the increases on the surviving edges.
# Following a minimum-degree neighbor therefore gives a trace with
# both alternating degree sequences strictly decreasing up to a bridge.
# The terminal unarmed--armed transition has unarmed degree >=6.
# In particular no unarmed--unarmed edge has both degrees <=5.
# Nor can any unarmed vertex have degree <=3: its chosen neighbor
# would be unarmed and would need a further neighbor of degree <=2.
# Formally choose the least unarmed degree, using armed degree >=3.

def deletion_coeff(d,b,armed):
    q = b-1
    # Other core neighbors of an armed root are armed (deg>=3) or
    # unarmed (deg>=6). An unarmed vertex of degree <=5 sees only
    # unarmed vertices of degree >=6. All other unarmed vertices
    # see core vertices of degree >=3. At most d-1 are also in N(v).
    floor = 6 if not armed and b<=5 else 3
    j = min(q-armed,d-1)
    out = hi(F(1,floor))
    avg = (out+hi(F(1,floor-1)))/2
    return (armed + (q-armed)*out + j*(avg-out))/(q+lo(q*(q+1)))

for d in range(6,14):
    opts = [(deletion_coeff(d,b,a),a,b) for a in range(2)
            for b in range(3 if a else 4,101)]
    U,a,b=max(opts)
    # For b>100: denominator >2q, q>=100.
    o=hi(F(1,3))
    z=(hi(F(1,2))-o)/2
    tail=o/2+((1-o)+(d-1)*z)/200
    print("deletion",d,"max type,deg",a,b,"upper/10^6",
          (max(U,tail)*10**6).__ceil__(),"threshold/10^6",
          (lo(F(1,d))*10**6).__floor__())

# Distance levels in the core at v have sizes 1,d,...,s_h, with
# interior sizes >=2. Replace any core degree b<4 by 4, adding
# 4-b dummy half-edges of weight 1/8 each. Only armed roots need
# this; each short arm gains >=(1-1/(2 sqrt(2)))/sqrt(b+1)
# over R(core), more than the dummy cost. The long arm instead gains
# >=1/sqrt(2)+(1/(2 sqrt(2)))/sqrt(b+1).
# By reverse edgewise AM-GM each level contributes >=s_i/g(M_i),
# g(x)=sqrt(x)/2+2/sqrt(x), M_i=max(4, degrees within one step)
# <= 5+sum_{|j-i|<=2} (s_j-2)_+.
# If the window has no excess, M_i<=5 and every vertex there
# (in level i) is armed: an unarmed degree <=5 would require
# unarmed neighbors of core degree >=6.
#
# g'(x) <= 1/(12 sqrt(3)); also integrating g' after increasing
# any s>=2 gives an increment <=(sqrt(s)-sqrt(2))/2.
# For the first nonzero increment use g(6)-2 <= both respective
# increments at s=3. Thus g(M_i)<=2+sum gamma(s_j) in nonflat
# windows, gamma(s)=min((s-2)/(12 sqrt(3)),(sqrt(s)-sqrt(2))/2)
# (check the intercept separately below).
def gup(x):
    return hi(x)/2+2/lo(x)
print("first increment",gup(6)-2,
      "slope lower",1/(12*hi(3)),
      "sqrt increment lower",(lo(3)-hi(2))/2)

# A level contributes >= 2*t*sqrt(s_i)-t^2*g(M_i) by a square,
# t=1/sqrt(2) for interior levels, 1/2 at singleton endpoints.
# At most four levels charge gamma(d) to level 1, one the singleton
# at level 0. Other excess sizes give nonnegative net credit since
# sqrt(2)>5/4. Both endpoints together give >=1, hence baseline h.
# For a flat window we still need to pay t²(g(5)-2) from arm gains.
# Inspect surplus AFTER dummy cost; reserve a universal long-arm
# bonus against the worse requirement r<=h+2.
c=1-hi(F(1,2))/2
def dummy(b):
    return F(max(0,4-b),8)
for b in (2,3,4,5):
    sh=c/hi(b+1)-dummy(b)
    lg=lo(F(1,2))+lo(F(1,2))/(2*hi(b+1))-dummy(b)
    print("flat armed core degree",b,"short/long residual lower",sh,lg)
print("flat penalty upper",(gup(5)-2)/2)
for d in range(6,26):
    gamma=min(F(d-2)/(12*lo(3)),(hi(d)-lo(2))/2)
    credit=lo(2*d)-2-F(7,4)*gamma
    print("degree",d,"certified level-1 credit/10^6",
          (credit*10**6).__floor__(),
          "short closes?",credit>=1,
          "long closes with 1/2 reserve?",credit+F(1,2)>=2)
```
