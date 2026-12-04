```python
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from pysat.solvers import Minisat22

# Try to certify all m=5,...,9 with a few weak, rational local obstructions.
# At l <= r <= h use a+l*b < 3 on false, a/h+b < 3 on true.
@lru_cache(None)
def query(p,q,l,H,R):
    n=p+2*q
    with Minisat22() as s:
        s.add_clause([-1])
        for i in range(p):
            s.add_clause([1+(1<<i)])
        for j in range(q):
            i=p+2*j
            s.add_clause([1+(3<<i)])
            for k in (i,i+1):
                s.add_clause([-(1+(1<<k))])
        for out,(alpha,beta) in enumerate(((F(1),l),(H,F(1)))):
            forbidden=[(a,b) for a in range(n+1) for b in range(n+1-a)
                       if alpha*a+beta*b>=3 and
                       (not a or alpha*(a-1)+beta*b<3) and
                       (not b or alpha*a+beta*(b-1)<3)]
            for x in range(1<<n):
                if x.bit_count()>R: continue
                up=[1+(x^(1<<i)) for i in range(n) if not x&(1<<i)]
                dn=[1+(x^(1<<i)) for i in range(n) if x&(1<<i)]
                guard,sgn=(-(1+x),1) if out else (1+x,-1)
                for a,b in forbidden:
                    for A in combinations(up,a):
                        for B in combinations(dn,b):
                            s.add_clause([guard]+[sgn*t for t in A+B])
        return s.solve()

for p,q,l,H in [(0,3,0,1),(0,3,1,F(1,2)),(0,3,3,0),
                (0,4,2,F(1,3)),(1,3,2,F(1,3))]:
    print((p,q,l,H), 'first UNSAT center radius:',
          next((R for R in range(p+2*q+1) if not query(p,q,l,H,R)),None),
          flush=True)
```

