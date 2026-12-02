```python
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, lcm

# For edge degrees x <= y, its squared difference of inverse square
# roots is <= y/(16*x*x): after taking nonnegative square roots the
# needed inequality is 4*sqrt(x*y) <= y+4*x.
# Check the squared certificate as coefficients of (y^2, xy, x^2).
lhs = (1, 2*4-16, 4**2)
rhs = (1, -2*4, 4**2)
assert lhs == rhs
print("edge inequality squared slack: (y-4*x)^2")

# With t=max(a,b), y<=2t. Charge at most c^2 edges to each length-c
# clique with x>=c, then at most four uncovered irregular rim edges
# with x>=2. All costs here are for one period.
cost_slope = 2*F(2,16) + 4*F(2,16*2**2)
gap_slope = 1-cost_slope
print("per-period deficit <=", cost_slope, "* t; gap/k >=",
      gap_slope, "* (t-2) +", 2*gap_slope-1)

def check(p,a,b,s,k):
    n = 2*k*p
    adj = [set() for _ in range(n)]
    def edge(u,v):
        adj[u].add(v)
        adj[v].add(u)
    for u in range(n):
        edge(u,(u+1)%n)
    for j in range(2*k):
        for start,c in ((j*p,a),(j*p+s,b)):
            for u,v in combinations(((start+i)%n for i in range(c+1)),2):
                edge(u,v)
    H = Counter(len(adj[u])*len(adj[v]) for u in range(n)
                for v in adj[u] if u<v)
    ecc = []
    for u in range(n):
        ds = {u:0}
        queue = deque([u])
        while queue:
            v = queue.popleft()
            for w in adj[v]:
                if w not in ds:
                    ds[w] = ds[v]+1
                    queue.append(w)
        assert len(ds)==n
        ecc.append(max(ds.values()))
    assert ecc == ecc[:p]*(2*k)
    # Exact R = sum_z terms[z]*sqrt(z), z squarefree.
    terms = Counter()
    for q,m in H.items():
        h = max(i for i in range(1,isqrt(q)+1) if q%(i*i)==0)
        z = q//(h*h)
        terms[z] += F(m,h*z)
    S = lcm(*(c.denominator for c in terms.values())) * 10**12
    lower = upper = F(0)
    for z,c in terms.items():
        h = isqrt(z*S*S)
        lower += c*h/S
        upper += c*(h+int(h*h != z*S*S))/S
    r = lower//1
    assert upper < r+1
    rad = min(ecc)
    t = max(a,b)
    if t >= 2:
        assert rad <= k*(p-t+1)
        assert lower-rad >= k*(gap_slope*t-1)
    else:
        assert lower == upper == rad
    print((p,a,b,s,k), "full degree products", sorted(H.items()),
          "R as (radicand, coefficient)", sorted(terms.items()),
          "floor(R)",r,"ecc by residue",ecc[:p],"radius",rad)

for args in ((4,1,1,1,2),(4,1,2,1,2),(5,2,2,1,2),(4,2,2,2,2)):
    check(*args)
```
