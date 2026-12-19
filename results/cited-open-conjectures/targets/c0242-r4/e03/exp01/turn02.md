```python
from itertools import accumulate
from math import prod, comb
import sympy as sp

A, B = sp.symbols("A B")

def equations(g):
    s = (0, *accumulate(g))
    w = s[-1]
    h = [(-1)**x * prod(x-y for y in s if y != x) for x in s]
    E = []
    for i in range(4):
        a,b,c = s[i:i+3]
        up = lambda l,r: prod(A+j for j in range(l+1,r+1))
        down = lambda l,r: prod(B+w-j for j in range(l,r))
        e = ((c-b)*h[i]*up(a,c)
             - (c-a)*h[i+1]*down(a,b)*up(b,c)
             + (b-a)*h[i+2]*down(a,c))
        E.append(sp.Poly(e,B,A,domain=sp.ZZ).primitive()[1])
    return s,E

def nonnegative_roots(P):
    assert not P.is_zero
    return sorted(int(x) for x in P.ground_roots() if x.is_Integer and x >= 0)

def moments(n,K):
    return tuple(sum((-1)**k*comb(n,k)*(2*k-n)**j for k in K) for j in range(4))

for g in [(3,1,5,1,3), (3,1,12,1,3)]:
    s,E = equations(g)
    G = sp.Poly(0,A,domain=sp.ZZ)
    for j in (3,1,2):
        R = E[0].resultant(E[j])
        if R.is_zero:
            print("shared component retained",g,(0,j),sp.factor(E[0].gcd(E[j]).as_expr()))
        else:
            G = G.gcd(R)
    print("gaps",g,"gcd of nonzero projection resultants:",sp.factor(G.primitive()[1].as_expr()))
    if G.is_zero:
        print("unresolved projection",g)
        continue
    candidates = nonnegative_roots(G)
    print("all nonnegative candidate left margins:",candidates)
    hits = []
    for a in candidates:
        H = sp.Poly(0,B,domain=sp.ZZ)
        for e in E:
            H = H.gcd(sp.Poly(e.as_expr().subs(A,a),B,domain=sp.ZZ))
        if H.is_zero:
            print("whole admissible vertical component",g,a)
            continue
        for b in nonnegative_roots(H):
            n = a+b+s[-1]
            K = tuple(a+x for x in s)
            m = moments(n,K)
            assert m == (0,0,0,0)
            hits.append((a,b,n,K,m))
    print("integer hits",hits)
    # Independent check: for the pending classes reflection swaps A and B
    # within the same rank-two residue class, so uniqueness forces A=B.
    H = sp.Poly(0,A,domain=sp.ZZ)
    for e in E:
        H = H.gcd(sp.Poly(e.as_expr().subs(B,A),A,domain=sp.ZZ))
    print("diagonal gcd:",sp.factor(H.primitive()[1].as_expr()))
```
