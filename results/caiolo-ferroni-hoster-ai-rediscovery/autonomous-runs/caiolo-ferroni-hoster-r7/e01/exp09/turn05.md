```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate
from math import comb
import sympy as sp

@cache
def free_shapes(b, k):
    # Enumerate ordinary set partitions of b labelled free coordinates.
    # Record the exponents of the braid factors and the unmarked singletons.
    shapes = Counter()
    blocks = []
    def visit(i):
        if i == b:
            exps = tuple(sorted(a for B in blocks for a in range(1, len(B))))
            h = sum(len(B) == 1 and B[0] >= k for B in blocks)
            shapes[len(blocks), exps, h] += 1
            return
        for B in blocks:
            B.append(i)
            visit(i+1)
            B.pop()
        blocks.append([i])
        visit(i+1)
        blocks.pop()
    visit(0)
    return tuple(shapes.items())

@cache
def reverse_char(exps):
    p = [1]
    for a in exps:
        p = [x-a*y for x,y in zip(p+[0], [0]+p)]
    return tuple(p)

@cache
def proper(b, k, d, m):
    # Sum actual lower-interval reverse characteristic polynomials by
    # jump rank and contraction type, independently of the flag recursion.
    C = {}
    for z in range(d):
        for l in range(max(0,z-b+k), min(z,k)+1):
            if z == 1 and not l:
                continue
            choose = comb(k,l)*comb(b-k,z-l)
            # Zero-block complement: either no zero coordinate, or exactly
            # one of the z-l unmarked coordinates zero. The other nonzero
            # coordinates must lie in distinct orbits of the phase group.
            zero = (tuple(1+i*m for i in range(z-1)) +
                    (1+(z-1)*m-(z-l),)) if z else ()
            for (s, braid, h), count in free_shapes(b-z,k-l):
                j = b-s
                if not 0 < j < d:
                    continue
                u = s if z else s-h
                mult = choose*count*m**(b-z-s)
                row = C.setdefault((j,u), [0]*(j+1))
                p = reverse_char(zero+braid)
                assert len(p) == j+1 and sum(p) == 0
                for i,c in enumerate(p):
                    row[i] += mult*c
    return C

def bark(p,j):
    assert sum(p) == 0
    return [(-1)**(j+1)*v for v in accumulate(p[:-1])]

@cache
def literal(b,k,d,m):
    C = proper(b,k,d,m)
    W = [1]+[0]*(d-1)
    for (j,u),p in C.items():
        W[j] += p[-1]
    # The truncated top's Mobius number closes the sum to zero.
    W.append(-sum(W))
    H = bark(W,d)
    for (j,u),p in C.items():
        a = bark(p,j)
        h = literal(b-j,u,d-j,m)[1]
        for i,v in enumerate(a):
            for l,w in enumerate(h):
                H[i+l] += v*w
    assert H == H[::-1]
    return tuple(W),tuple(H)

def gamma(H):
    g = []
    D = len(H)-1
    for i in range(D//2+1):
        g.append(H[i]-sum(c*comb(D-2*h,i-h) for h,c in enumerate(g)))
    return tuple(g)

M = sp.Symbol("m")
def interp(values):
    out = 0
    for i in range(len(values)):
        out += values[0]*sp.prod(M-2-j for j in range(i))/sp.factorial(i)
        values = [b-a for a,b in zip(values,values[1:])]
    return sp.factor(out)

G = {}
for k in range(7):
    G[k] = tuple(interp(list(v)) for v in
                 zip(*(gamma(literal(6,k,6,m)[1]) for m in range(2,8))))
    assert tuple(g.subs(M,19) for g in G[k]) == gamma(literal(6,k,6,19)[1])
step = tuple(sp.factor(b-a) for a,b in zip(G[0],G[1]))
for k in range(7):
    assert all(sp.expand(g-a-k*s)==0 for g,a,s in zip(G[k],G[0],step))
print("Rank six: Gamma(k)=Gamma(0)+k*step, in ascending gamma degree.")
print("Gamma(0) =",G[0],"\nstep =",step,flush=True)

for n,k,r,m in [(6,1,6,3),(7,6,7,2),(8,7,7,2),(9,8,7,3)]:
    W,H = literal(n,k,r,m)
    g = gamma(H)
    print("n,k,r,m", (n,k,r,m), "reversed characteristic",W,
          "dual Chow",H,"gamma",g,flush=True)
    if r==7:
        a,b,c,d = g
        print("512*Gamma(-1/8), Gamma(-1), discriminant:",
              512*a-64*b+8*c-d, a-b+c-d,
              b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d,
              flush=True)
```
