```python
from sympy import ZZ
from sympy.polys.rings import ring

R, q = ring("q", ZZ)
r = (0, 1, 1, 2, 2, 2, 3)
G = {(0, 0): R.one}
for h in range(1, 4):
    for k in range(h+1):
        G[h,k] = G.get((h-1,k), R.zero) + q**(h-k)*G.get((h-1,k-1), R.zero)

# Independent computation from flag counts and Theorem 4.9.
def flag_gamma(m, n):
    above = ((1,m,n,1,1,m*n,1), (0,1,0,1,0,n,1), (0,0,1,0,1,m,1),
             (0,0,0,1,0,0,1), (0,0,0,0,1,0,1), (0,0,0,0,0,1,1),
             (0,0,0,0,0,0,1))
    by_rank = {}
    for a in range(4):
        for s in range(7):
            by_rank[a,s] = [[] for _ in range(7)]
            for b in range(a,4):
                for t,c in enumerate(above[s]):
                    if c and (a,s) != (b,t):
                        z = c*G[3-a,b-a]*q**((3-b)*(r[t]-r[s]))
                        by_rank[a,s][b+r[t]].append(((b,t),z))
    flags = [{(0,0):R.one}]
    for mask in range(1,32):
        k = mask.bit_length()
        paths = {}
        for source,c in flags[mask ^ (1<<(k-1))].items():
            for target,w in by_rank[source][k]:
                paths[target] = paths.get(target,R.zero) + c*w
        flags.append(paths)
    beta = [sum(z.values(),R.zero) for z in flags]
    for j in range(5):
        for mask in range(32):
            if mask & (1<<j):
                beta[mask] -= beta[mask ^ (1<<j)]
    return [sum((beta[31^s] for s in range(16)
                 if not (s & (s<<1)) and s.bit_count()==k), R.zero)
            for k in range(3)]

a,b,c = flag_gamma(2,2), flag_gamma(2,3), flag_gamma(3,3)
# Basis 1, u+v, uv for u=m-2, v=n-2.
rows = [(x,y-x,z-2*y+x) for x,y,z in zip(a,b,c)]
def compressed(p):
    if not p:
        return 0
    lo = min(k for k, in p)
    hi = max(k for k, in p)
    return (lo, tuple(int(p.get((k,),0)) for k in range(lo,hi+1)))
for i,row in enumerate(rows):
    print("gamma",i,"(lowest q exponent, ascending coefficients) per basis term:",
          [compressed(p) for p in row])

S,Q,U,V = ring("Q,U,V",ZZ)
def lift(p,t):
    return sum((c*t**k for (k,),c in p.items()), S.zero)
g = [lift(x,Q)+lift(y,Q)*(U+V)+lift(z,Q)*U*V for x,y,z in rows]
for t,m,n in ((2,2,2),(3,2,3),(5,5,5)):
    print("flag check",(t,m,n),tuple(sum(int(c)*t**i*(m-2)**j*(n-2)**k
          for (i,j,k),c in p.items()) for p in g))
D = g[1]**2 - 4*g[0]*g[2]
assert min(i for i,j,k in D) == 6
for shift in (0,1,2):
    ds = sum((c*(Q+shift)**(i-6)*U**j*V**k for (i,j,k),c in D.items()), S.zero)
    print("shift",shift,"nonzero terms",len(ds),"negative",sum(c<0 for c in ds.values()),
          "degree bounds",tuple(max(key[d] for key in ds) for d in range(3)))
    if shift == 2:
        print("minimum coefficient by u^j v^k (including zeros):",
              [[min(int(ds.get((i,j,k),0)) for i in range(19))
                for k in range(3)] for j in range(3)])
```
