```python
from itertools import combinations
from math import comb
import sympy as S

def mask(s):
    return sum(1 << i for i in s)

B = [mask((i,i+4)) for i in range(4)]
X = B[0] | B[2]
Q = [i|j for i,j in combinations(B,2) if i|j != X]
H = Q+[mask(s) for s in combinations(range(8),3)
       if not any(mask(s)&q == mask(s) for q in Q)]
L = [mask(s) for s in combinations(range(8),2)]
assert max(sum(h&l == l for h in H)-1 for l in L)==5

# Compress the turn-9 credit calculation. With n tall hyperplanes,
# q of them quads, and s active lines, net credit after low cubes is
# <= 5s and <= 3n+3q+(5-q)-s <= 3n+15-s.
# Taking 1/6 of the first and 5/6 of the second gives
# 2V <= 2a^3+25 - sum_tall (2c^3-5).
f = lambda z:z*(z-1)*(z-2)
cost = lambda z:2*z**3-5
R = lambda z:cost(z)/f(z)
x,y,z = S.symbols("x y z",nonnegative=True)
def certify(label,expr):
    p,q = S.fraction(S.cancel(expr))
    pc = S.Poly(p,x,y).coeffs()
    qc = S.Poly(q,x,y).coeffs()
    ok = min(pc)>=0 and min(qc)>=0 and q.subs({x:0,y:0})>0
    print(label, "nonnegative-coefficient certificate",bool(ok),
          "constant numerator",p.subs({x:0,y:0}),"smallest numerator coefficient",min(pc))
    return bool(ok)

assert certify("R decreasing at z>=3",(-S.diff(R(z),z)).subs(z,x+3))
G = lambda a:f(a-1)+6
cap = lambda a:2*a**3+25
a=x+6
certify("m<=a/2, a>=6",G(a)*R(a/2)-cap(a))
m=x+4
a=2*m-1
certify("2m=a+1, m>=4",4*cost(m)+(G(a)-4*f(m))*R(m-1)-cap(a))
# At m=3, 2m=a+1, the clique cap of four already excludes P<0.
def gap(u,j):
    m=u+1+j
    a=2*u+j
    return cost(m)+(G(a)-f(m))*R(u)-cap(a)
certify("2m>=a+3, u>=3",gap(x+3,y+1))
certify("2m=a+2, u>=8",gap(x+8,0))

# Identify and solve all small exceptions to the ratio bound. This is
# an integer unbounded knapsack relaxation: ignore incidence, allow any
# number of carriers, and minimize adjusted cube cost for scoring at
# least the necessary integer Euler score.
for u in range(3,8):
    a=2*u
    m=u+1
    v=gap(S.Integer(u),0)
    need=(G(a)-f(m))//6
    dp=[0]*(need+1)
    choice=[0]*(need+1)
    for k in range(1,need+1):
        dp[k],choice[k]=min((cost(t)+dp[max(0,k-comb(t,3))],t)
                            for t in range(3,u+1))
    k=need
    selected=[m]
    while k>0:
        t=choice[k]
        selected.append(t)
        k-=comb(t,3)
    print("a,m",a,m,"rational margin",v,"integral margin",
          cost(m)+dp[need]-cap(a),"minimum-cost height multiset",selected)
```

