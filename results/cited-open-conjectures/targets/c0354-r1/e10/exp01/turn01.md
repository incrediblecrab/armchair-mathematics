```python
from math import comb
from itertools import product
from collections import Counter
from importlib.util import find_spec
from shutil import which

def tail(m, k):
    return sum(comb(m, h) for h in range(k, m + 1))

def katona(m, t):
    r = m - (m - t) % 2
    return (1 << (m - r)) * tail(r, (r + t) // 2)

def template(n, b, i):
    s = (n - 24) // 2
    j = s - i
    l, r = 12 - b + 2*i, 11 + b + 2*j
    return l, n - 1 - r, 12 - b + i, j

def profile_count(cuts, t):
    l, y, k, j = t
    count = 1
    for start, stop, lo, hi in [(0,l,k,l),(l,y,0,y-l),(y,cuts[-1],0,j)]:
        coeff = [1]
        for a,b in zip(cuts,cuts[1:]):
            if start <= a < b <= stop:
                new = [0]*(len(coeff)+b-a)
                for h,v in enumerate(coeff):
                    for z in range(b-a+1):
                        new[h+z] += v
                coeff = new
        count *= sum(coeff[lo:hi+1])
    return count

print("Flow backends:", {m:find_spec(m) is not None for m in ['maxflow','ortools','igraph','numba']},
      "compiler:", which('g++') or which('clang++'))
for n in (62,61):
    m, s = n-1, (n-24)//2
    P = max(katona(h,12)*katona(n-h,12) for h in range(12,n-11))
    def size(t):
        l,y,k,j = t
        return tail(l,k)*(1 << (y-l))*tail(m-y,m-y-j)
    survivors = []
    for i,h in product(range(s+1), repeat=2):
        u,v = template(n,0,i),template(n,1,h)
        total = size(u)+size(v)
        if total < P: continue
        cuts = sorted({0,m,*u[:2],*v[:2]})
        a,b = profile_count(cuts,u),profile_count(cuts,v)
        survivors.append((total-P,a*b,i,h,a,b))
    print("n, product, all pairs, raw-size survivors:",n,P,(s+1)**2,len(survivors))
    print("survivors by cut-index distance:",sorted(Counter(abs(i-h) for _,_,i,h,_,_ in survivors).items()))
    print("largest raw surplus:",max(survivors))
    print("largest profile comparison:",max(survivors,key=lambda a:a[1]))
    print("total profile comparisons before symmetry:",sum(row[1] for row in survivors))
```
