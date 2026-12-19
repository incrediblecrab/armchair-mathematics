```python
from itertools import product
from math import gcd

def indices(n, c, k, q):
    if not 0 <= k <= c:
        return None
    e = (q - k*(k-1)//2) % n
    if e > k*(c-k):
        return None
    if k == 0:
        return ()
    a, r = divmod(e, k)
    return tuple(i + a + (i >= k-r) for i in range(k))

def choices(n, R):
    h = n//2
    L = {}
    J = {}
    for i in range(h+1):
        left = (indices(n,h,n-R-i,-h*R), indices(n,h,i,0))
        right = (indices(n,h+1,R-i,0), indices(n,h,i,0))
        if None not in left:
            L[i] = left
        if None not in right:
            J[i] = right
    return L, J

# Does the same R as in the general argument also suffice at its exceptions?
for n,g in [(9,3),(15,3),(15,5),(21,3),(21,7),(25,5),(27,3),(33,3),(39,3)]:
    R, m = (n-g)//2, n//g
    L,J = choices(n,R)
    sizes = [len({(a*i+c*j)%m for i,j in product(L,J)})
             for a,c in product(range(1,m), repeat=2) if gcd(a,c,m)==1]
    print((n,g,R), "offset pairs",len(sizes),"minimum residue coverage",min(sizes),"/",m)

# Boundary (g-2)(m-1)=14, neither normalized offset a unit, both slopes varying.
n,g,u,v,t,w,b,s = 45,3,9,15,15,9,1,3
h,R = n//2,(n-g)//2
L,J = choices(n,R)
i,j = next((i,j) for i,j in product(L,J) if (R*b+u*i+v*j)%n==0
           and all(3 <= len(z) <= c-3 for z,c in zip(L[i]+J[j],(h,h,h+1,h))))
runs = [[(x0+p,(y0+p*slope)%n) for p in range(c)]
        for x0,y0,slope,c in [(0,0,0,h),(0,u,t,h),(h,b,s,h+1),(h,b+v,s+w,h)]]
A = set().union(*map(set,runs))
W = [run[p] for run,idx in zip(runs,L[i]+J[j]) for p in idx]
tot = tuple(map(sum,zip(*W)))
assert len(A)==2*n-1 and len(set(W))==n and all(z%n==0 for z in tot)
print("n=45 witness: k =",tuple(map(len,L[i]+J[j])),
      "index sums =",tuple(map(sum,L[i]+J[j])), "coordinate sums =",tot)
```
