```python
from math import comb
from collections import Counter
import numpy as np

# Basis X^k y^(2u) z^(2v), X=x-1. Expand in x before differentiating.
basis = [(k,u,v) for k in range(5) for u in range(5-k) for v in range(5-k-u)]
idx = {b:i for i,b in enumerate(basis)}
n = len(basis)
assert n == 35

def D(f):
    out = Counter()
    for (a,b,c), w in f.items():
        if a: out[a-1,b+1,c+1] += a*w
        if b: out[a+1,b-1,c+1] += b*w
        if c: out[a+1,b+1,c-1] += c*w
    return out

def H(f):
    out = Counter()
    for (a,b,c), w in f.items():
        out[a+2,b,c] += (b+c)*w
        out[a,b+2,c] += (a+c)*w
        out[a,b,c+2] += (a+b)*w
    return out

def project(f):
    col = np.zeros(n, dtype=object)
    for (a,b,c), w in f.items():
        assert b % 2 == c % 2 == 0
        u,v = b//2,c//2
        for k in range(min(a,4-u-v)+1):
            col[idx[k,u,v]] += w*comb(a,k)
    return col

S = np.zeros((n,n), dtype=object)
T = S.copy()
for j,(k,u,v) in enumerate(basis):
    f = {(a,2*u,2*v): (-1)**(k-a)*comb(k,a) for a in range(k+1)}
    S[:,j] = project(D(D(f)))
    twice = S[:,j] + project(H(f))
    assert all(w % 2 == 0 for w in twice)
    T[:,j] = twice // 2
assert np.all(S >= 0) and np.all(T >= 0)

root = np.zeros(n, dtype=object)
root[idx[0,0,0]] = root[idx[1,0,0]] = 1
rows = np.eye(n, dtype=object)[[idx[0,j,4-j] for j in range(3)]]
v = T @ (T @ root)
assert [v[idx[0,j,2-j]] for j in range(3)] == [1,10,1]

grid = list(range(65)) + [96,128,192,256,384,512,768,1024]
def squares(M):
    p = [M]
    while (1 << len(p)) <= max(grid):
        p.append(p[-1] @ p[-1])
    return p

def act(p, e, v, left):
    for j in range(e.bit_length()):
        if e & (1 << j):
            v = p[j] @ v if left else v @ p[j]
    return v

ps, pt = squares(S), squares(T)
R = {e:act(ps,e,rows,False) for e in grid}
U = {e:act(pt,e,rows,False) for e in grid}
s0 = {e:act(ps,e,root,True) for e in grid}
t0 = {e:act(pt,e,root,True) for e in grid}

# Q(q)=A*q^2+B*q+C-2*A, where the slice is t^2 Q(t+1/t).
# Q(-2) and B-4A are also tested, so a discriminant sign isn't used alone.
for order in ("doubletons first","singletons first"):
    count = 0
    best = None
    hit = None
    for r,s in sorted(((r,s) for r in grid for s in grid if r+s>=4),
                      key=lambda pair:(sum(pair),pair)):
        A,B,C = R[s] @ t0[r] if order=="doubletons first" else U[r] @ s0[s]
        delta = B*B-4*A*(C-2*A)
        assert A > 0 and B >= 4*A and C-2*B+2*A >= 0
        count += 1
        if best is None or delta*best[1] < best[0]*B*B:
            best = (delta,B*B,r,s)
        if delta < 0:
            hit = (r,s,A,B,C,delta)
            break
    d,den,r,s = best
    print(order, "tested", count, "minimum floor(10^9 Delta/B^2)", 10**9*d//den,
          "at", (r,s), flush=True)
    if hit:
        import sys
        sys.set_int_max_str_digits(0)
        print("COUNTEREXAMPLE r,s,A,B,C,Delta =", hit, flush=True)
        break
    print("sample (r,s)=(2,2):", list(R[2] @ t0[2] if order=="doubletons first"
                                         else U[2] @ s0[2]), flush=True)
else:
    # Can a fixed sign separator certify the *unbounded* search?
    # For every possible last L pairs of a two-run composition, test the
    # three output functionals on every nonconstant input basis monomial.
    # Strict positivity implies Q(-8)<0<Q(-2), with positive leading term.
    a,b,c = rows
    F = np.array([a, 2*a-2*b+c, 8*b-c-62*a], dtype=object)
    powers = [[np.eye(n,dtype=object)] for _ in range(2)]
    for P,M in zip(powers,(T,S)):
        for _ in range(32):
            P.append(M @ P[-1])
    tp,sp = powers
    nc = [j for j in range(n) if basis[j] != (0,0,0)]
    for L in range(4,33):
        bounds = []
        for r in range(L+1):
            s = L-r
            for V in ((F @ sp[s]) @ tp[r], (F @ tp[r]) @ sp[s]):
                assert np.all(V[:,idx[0,0,0]] == 0)
                bounds.append([min(row[nc]) for row in V])
        minima = [min(col) for col in zip(*bounds)]
        if min(minima) > 0:
            print("UNBOUNDED SUFFIX CERTIFICATE: L =", L,
                  "minima for A,Q(-2),-Q(-8) =", minima)
            print("short cases 4 <= r+s < L already included in grid")
            break
    else:
        print("No uniform strict column certificate through suffix length 32.")
```
