```python
from collections import Counter

def check(q):
    m = 2*q + 1
    k, d, l = m, 0, 1
    V = range(m+1)
    H = set(range(q+2, m))
    F = [{(v+h) % m for h in range(1, q+1)} | ({k} if v in H else set())
         for v in range(m)] + [set(range(q+1))]
    N = [{u} | F[u] for u in V]
    R = [set().union(*(N[u] for u in f)) for f in F]
    M = [[2*int(j in F[v])-int(j in R[v]) for j in V] for v in V]
    w = [1]*m + [0]
    y = [2]*m + [1]
    y[0], y[1], y[q+1] = 0, 1, 0
    assert all(v not in R[v] for v in V)
    assert all(sum(M[v][j]*w[j] for j in V) == (v == k) for v in V)
    assert all(sum(y[v]*M[v][j] for v in V) == (j == l) for j in V)
    assert all(M[k][j]-M[0][j] == (j == 0) for j in V)

    def verify(v, marked, t):
        a = Counter()
        b = Counter()
        for (u,j), z in t.items():
            assert z > 0 and u in F[v] and j in N[u]
            a[u] += z
            b[j] += z
        assert all(a[u] == 2*w[u]*int(u in F[v])-int(v==k and u==marked) for u in V)
        assert all(b[j] == w[j]*int(j in R[v]) for j in V)

    # Every choice of the deficient owner in row k is routable.
    for marked in F[k]:
        t = Counter()
        j = 0
        for u in range(q+1):
            for _ in range(2-int(u==marked)):
                t[u,j] += 1
                j += 1
        verify(k, marked, t)

    S = set(range(1,m))
    union = separate = 0
    for v in V:
        U = F[v] & S
        supply = 2*len(U)
        union += y[v]*min(supply, sum(w[j] for j in set().union(*(N[u] for u in U))-S))
        separate += y[v]*min(supply, sum(w[j] for u in U for j in N[u]-S))

    crossings = []
    for maximize in (False, True):
        P = Counter()
        for v in V:
            t = Counter()
            for u in F[v]-{k}:
                t[u,u] += 1
                if (v,u) != (k,d):
                    t[u,(u+q)%m] += 1
            if maximize and q+1 <= v < 2*q:
                u = v+1
                j = (u+q)%m
                del t[0,0], t[u,j]
                t[u,0] += 1
                t[0,j] += 1
            verify(v,d,t)
            for edge,z in t.items():
                P[edge] += y[v]*z
        div = [sum(z*(int(u==i)-int(j==i)) for (u,j),z in P.items()) for i in V]
        assert div == [int(i==l)-int(i==d) for i in V]
        if not maximize:
            nonloops = Counter({e:z for e,z in P.items() if e[0]!=e[1] and z})
            expected = Counter({(u,(u+q)%m): 2*q-2 for u in range(m)})
            expected[1,q+1] += 1
            expected[q+1,0] += 1
            assert nonloops == expected
        forward = sum(z for (u,j),z in P.items() if u in S and j not in S)
        backward = sum(z for (u,j),z in P.items() if u not in S and j in S)
        crossings.append((forward,backward))

    # Each predecessor row of 0 other than k supplies two at 0 but has
    # capacity only one outside S. This gives the matching lower bound.
    forced_backward = sum(y[v] for v in range(m) if 0 in F[v])
    assert forced_backward == 2*q-2
    assert crossings == [(2*q-1, forced_backward), (union, union-1)]
    assert (union,separate) == (4*q-5, 2*q*q-2*q+1)
    return crossings, union, separate

for q in range(2, 41):
    result = check(q)
    if q in (2,3,10,40):
        print("q =", q, "(min/max crossing pairs, union bound, separate bound) =", result)
```
