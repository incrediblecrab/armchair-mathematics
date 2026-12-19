```python
from math import gcd
from time import monotonic

# Measure a necessary frontier width, not just the width at the budget cutoff.
# If L_a = L_b for nested remaining lattices, every choice in layers [a,b)
# passes all lattice tests through b when the preceding bits are zero.
def reduce_col(x, B, start=0):
    x = list(x)
    for i in range(start, 4):
        p = B[i]
        if p is not None and x[i]:
            q = x[i] // p[i]
            if q:
                for j in range(i, 4):
                    x[j] -= q*p[j]
    return tuple(x)

def insert(B, x):
    x = reduce_col(x, B)
    if not any(x):
        return B
    B = list(B)
    for i in range(4):
        b = x[i]
        if not b:
            continue
        p = B[i]
        if p is None:
            B[i] = x if b > 0 else tuple(-t for t in x)
            break
        a = p[i]
        g = gcd(a, b)
        if g == a:
            x = tuple(t - (b//a)*h for t,h in zip(x,p))
        else:
            v = pow(b//g, -1, a//g)
            u = (g-v*b)//a
            B[i] = tuple(u*h+v*t for h,t in zip(p,x))
            x = tuple((a//g)*t-(b//g)*h for h,t in zip(p,x))
    for i in reversed(range(4)):
        if B[i] is not None:
            B[i] = reduce_col(B[i], B, i+1)
    return tuple(B)

def widths(n):
    N = n-1
    edge = N//4
    L = (n+1)//2
    V = []
    q, prev = 1, 0
    for k in range(n):
        s = 1-2*(k&1)
        V.append((s*(q+prev), s*q, s*k*q, s*k*k*q))
        prev, q = q, q*(N-k)//(k+1)
    H = [None]*(edge+1)
    B = (None,)*4
    g = 0
    for i in reversed(range(L)):
        h = N-i
        pair = (V[i],) if i == h else (V[i],V[h])
        ng = gcd(g, *(x for v in pair for x in v))
        if g and g != ng:
            B = tuple(None if p is None else tuple(x*(g//ng) for x in p) for p in B)
        g = ng
        for v in pair:
            B = insert(B, tuple(x//g for x in v))
        if i <= edge:
            H[i] = (g,B)
    # Exact equality checked in a common scaling; g is the lattice content.
    runs = []
    a = 0
    for b in range(1,edge+1):
        if H[b] != H[a]:
            if b-1>a:
                runs.append((a,b-1))
            a=b
    if a<edge:
        runs.append((a,edge))

    def certify(a,b):
        g,B = H[b]
        assert H[a] == H[b]
        A, W = 0, 0
        mag = [0]*4
        for i in range(a,b):
            c = abs(V[i][1])
            w = (N-2*i)*c
            # m0 separates the signed pair sums (differences bounded by 2).
            # Once those agree, m1 separates orientations (differences <= 1).
            assert c>2*A and w>W
            A += c
            W += w
            for v in (V[i],V[N-i]):
                assert all(x%g==0 for x in v)
                assert not any(reduce_col(tuple(x//g for x in v),B))
                for j,x in enumerate(v):
                    mag[j] += abs(x)
        # One positive and one negative remaining central column suffice
        # to certify both coordinate bounds for every subset simultaneously.
        k = N//2
        assert b<=k and k+1<=N-b
        for j in range(4):
            assert min(V[k][j],V[k+1][j]) <= -mag[j]
            assert max(V[k][j],V[k+1][j]) >= mag[j]
        return 2*(b-a)

    best = max(runs,key=lambda p:p[1]-p[0])
    power = certify(*best)
    early = next((p for p in runs if p[1]-p[0]>=8),None)
    if early:
        certify(early[0],early[0]+8)
    print("n",n,"first_8_flat_layers_start",early[0] if early else None,
          "longest_flat_run_in_first_quarter",best,
          "guaranteed_distinct_states_at_depth",best[1],"at_least_2^",power,
          "flat_runs_tested_for_equality",len(runs),flush=True)

t0 = monotonic()
for n in range(8193,8205):
    widths(n)
print("elapsed",round(monotonic()-t0,2))
```
