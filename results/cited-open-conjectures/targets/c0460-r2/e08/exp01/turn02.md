```python
from fractions import Fraction as Q
from math import isqrt
from collections import Counter

# All-direct core: h vertices, core degrees c, actual degrees d=c+b.
# Shortening each length-2 tail to length 1 saves at least 1/2 in R:
# its saving is 1/sqrt(2) - (1-1/sqrt(2))/sqrt(d), d>=3.
# In a core spanning tree containing a maximum core star (degree g),
# any path uses at most h+1-g core edges and at most two tails.
# Thus a violation needs h-2R_trim > g-min(t,2) >= Delta-3.
#
# Split h-2R_trim over direct edges, charging each type (c,b) at an end
# (1-2*b/sqrt(d))/c, and subtracting the edge's 2/sqrt(d*d').
# Split 2k-2 similarly, charging (c-2)/c at each end.
T = 10**9
def inv(d):
    u = isqrt(T*T//d)
    return Q(u,T), Q(u+(u*u*d != T*T),T)

def edge_bounds(i,j):
    c,b = i
    e,f = j
    x,X = inv(c+b)
    y,Y = inv(e+f)
    lo = (1-2*b*X)/c + (1-2*f*Y)/e - 2*X*Y
    hi = (1-2*b*x)/c + (1-2*f*y)/e - 2*x*y
    return lo,hi,Q(c-2,c)+Q(e-2,e)

# c=2 requires b=1. Its endpoint charge is negative and the opposite
# charge is <=1/e < 2/sqrt(3*(e+1)). Every such pair is harmless.
# For c>=3, marking an endpoint only decreases its edge defect:
# sqrt((c+1)/c)-1 < 1/c, and the opposite inverse degree root is <=1.
# For both unmarked the ratio is (u-v)^2/[2(1-u^2-v^2)] for
# 0<v<=u<=1/sqrt(3). It increases with u and decreases with v
# (u^2+uv<1). Hence (3,Delta) maximizes it, and its limit is 1/4.
def rho(D):
    lo,hi,ex = edge_bounds((3,0),(D,0))
    return lo/ex,hi/ex

# Independently verify the sharp pair and all marked cases through D=161.
D = 161
types = [(c,b) for c in range(2,D+1) for b in (0,1) if 3<=c+b<=D]
winner = ((3,0),(D,0))
ref,_ = rho(D)
cases = Counter()
for ii,i in enumerate(types):
    for j in types[ii:]:
        lo,hi,ex = edge_bounds(i,j)
        if (i,j)==winner:
            continue
        if i[0]==2 or j[0]==2:
            assert hi<0
            cases["negative: degree-two core endpoint"] += 1
        else:
            assert hi < ref*ex
            cases["strictly below extremal ratio"] += 1
print("Direct type-pair check at Delta=161:",dict(cases),"unique maximizer",winner)

# A certified exclusion holds if rho(D)*(2k-2) <= D-3.
# Small degrees here are not assumed excluded unless stated explicitly.
def last_excluded(D):
    l,u = rho(D)
    if not u:
        return None
    a = 1 + (D-3)//(2*u)
    assert l*(2*(a+1)-2) > D-3
    return a
for D in (10,50,100,160,161,162,192,256,512,1024,4096):
    print("Delta",D,"all ranks through",last_excluded(D))

K = last_excluded(161)
# For D beyond this finite check the analytic bound rho<1/4 suffices.
end = (K-1)//2+4
tab = [(last_excluded(d),d) for d in range(161,end+1)]
assert min(tab)==(K,161)
print("Uniform exclusion for every Delta>=161: k <=",K,
      "; exact finite degree range", (161,end),"; larger Delta use rho<1/4.")
print("Degrees not excluded at first subsequent rank:",
      [d for v,d in tab if v<K+1])
print("At Delta=161, rho=(1/sqrt(3)-1/sqrt(161))^2/(4/3-2/161);"
      " rational isolating interval:",rho(161))
```
