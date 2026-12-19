```python
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import factorial
import sympy as S

a,b,c,d,m = S.symbols("a b c d m")
x = (a,b,c,d)
P = a*c + (1+b)*(1+b*d)
Q = 1+c+b*d
R = a*c*(1+c) + (1+b)*Q

# Independently recover the three Laurent numerators by flips.
p16, p25, p46 = (1+b)/a, (1+b*d)/c, (1+c)/d
p24 = (1+p25)/d
p15 = (1+p16*p25)/b
p14 = (p46+p16*p24)/b
assert all(S.cancel(v)==0 for v in (a*b*c*p15-P, c*d*p24-Q, a*b*c*d*p14-R))

N = 10
U = [u for u in product(range(N+1), repeat=4) if sum(u)<=N]
def terms(f):
    return {u:int(v) for u,v in S.Poly(f,*x).terms() if sum(u)<=N}

def multiply(A,B):
    out = defaultdict(int)
    for u,v in A.items():
        for w,t in B.items():
            z = tuple(i+j for i,j in zip(u,w))
            if sum(z)<=N:
                out[z] += v*t
    return out

H = factorial(N)
zero = S.Poly(0,m,domain=S.ZZ)
basis = [S.Poly(H,m,domain=S.ZZ)]
for h in range(N):
    basis.append((basis[-1]*S.Poly(m-h,m)).exquo_ground(h+1))
# basis[h] = 10! * binom(m,h), so all root isolation is over ZZ.

@lru_cache(None)
def sign_test(p):
    intervals = p.intervals(eps=S.Rational(1,4))
    probes = {1}
    for (lo,hi),mult in intervals:
        # Probe each integer in the isolator and the nearest integers on either
        # side. Every root-free component containing a positive integer is met.
        probes.update(range(max(1,int(S.floor(lo))-1), int(S.ceiling(hi))+2))
    bad = next((k for k in sorted(probes) if p.eval(k)<0), None)
    return bad, bool(p.eval(S.Rational(3,2))<0)

for r in (1,2,3):
    G = terms(P**r*Q - 1)
    assert (0,0,0,0) not in G
    layer = terms(R)
    C = dict.fromkeys(U,zero)
    first = {}
    for h in range(N+1):
        for u,v in layer.items():
            assert v>0
            first.setdefault(u,h)
            C[u] = C[u] + basis[h].mul_ground(v)
        if h<N:
            layer = multiply(layer,G)

    total = nonzero = two_neighbors = neg_half = gaps = 0
    maxdeg = 0
    failures = []
    for u in U:
        if sum(u)==N:
            continue
        for j in range(4):
            if u[j]==0:
                continue
            l, rr = list(u), list(u)
            l[j] -= 1
            rr[j] += 1
            A,B,E = C[tuple(l)], C[u], C[tuple(rr)]
            total += 1
            two_neighbors += int(not A.is_zero and not E.is_zero)
            D = B*B-A*E
            if D.is_zero:
                continue
            nonzero += 1
            maxdeg = max(maxdeg,D.degree())
            k, half = sign_test(D.primitive()[1])
            neg_half += int(half)
            if k is not None:
                failures.append((r,k,u,j,tuple(f.eval(k)/H for f in (A,B,E))))

    # In the cutoff, a coefficient is present exactly when m >= first[u].
    # Therefore support for all integer m >= 10 equals support at m = 10.
    for k in range(1,N+1):
        for j in range(4):
            slices = defaultdict(list)
            for u,h in first.items():
                if h<=k:
                    slices[u[:j]+u[j+1:]].append(u[j])
            gaps += sum(max(q)-min(q)+1!=len(q) for q in slices.values())

    print(dict(r=r, offsets=len(U), eventually_present=len(first), triples=total,
               nonzero_D=nonzero, both_neighbors_eventually_present=two_neighbors,
               max_degree_D=maxdeg, negative_at_m_3_over_2=neg_half,
               integer_failures=len(failures), cutoff_gapped_slices=gaps))
    if failures:
        print("First failure (r,m,center numerator offset,zero-based direction,triple):",
              failures[0])
    if r==3:
        triple = [C[1,2,k,1] for k in (1,2,3)]
        print("Mixed c-triple, numerator offsets (1,2,k,1), k=1,2,3; at m=2:",
              [f.eval(2)/H for f in triple])
        print("Its determinant for symbolic m:",
              S.factor((triple[1]**2-triple[0]*triple[2]).as_expr()/H**2))
```
