```python
from math import comb
from functools import cache

X = (0, -7, -2, -1)
signs = (1, -1, 1, -1)

@cache
def values(N, n, p):
    m = N - n
    states = sorted((i+j+b, b, i, j)
                    for b in (0, 1)
                    for i in range(min(m, 6)+1)
                    for j in range(min(n, 6)+1)
                    if i+j+b < 7 and (b == 0 or i+j > 0))
    states.append((7, 2, 0, 0))
    L = len(states)
    rank = [s[0] for s in states]
    Z = [[0]*L for _ in states]
    M = [[0]*L for _ in states]
    H = [[0]*len(X) for _ in states]
    H[-1] = [1]*len(X)
    for s, (_, b, i, j) in enumerate(states):
        for t in range(s, L):
            _, c, u, v = states[t]
            if c == 2:
                Z[s][t] = 1
            elif c >= b and u >= i and v >= j:
                Z[s][t] = comb(m-i, u-i)*comb(n-j, v-j)
                if c == 0:
                    Z[s][t] *= 2**(u-i)*p**(v-j)
    for s in reversed(range(L)):
        M[s][s] = 1
        for t in range(s+1, L):
            M[s][t] = -sum(M[s][w]*Z[w][t] for w in range(s,t))
            d = rank[t]-rank[s]
            for l,x in enumerate(X):
                K = (-1)**d * sum(M[s][w]*x**(rank[w]-rank[s])*Z[w][t]
                                  for w in range(s,t+1))
                q, r = divmod(K, x-1)
                assert r == 0
                H[s][l] += q*H[t][l]
    return tuple(H[0])

# At p=3, binom(N-7,a) binom(n,j) are a Newton basis.
# Mixed differences recover the coefficients for general p, since
# marking j long legs supplies exactly (p-2)^j.
C = {}
for a in range(7):
    for j in range(7-a):
        C[a,j] = tuple(sum((-1)**(a+j-u-v)*comb(a,u)*comb(j,v)
                           *values(7+u,v,3)[l]
                           for u in range(a+1) for v in range(j+1))
                       for l in range(4))

print("j: minima over a of C(0), -C(-7), C(-2), -C(-1)")
for j in range(7):
    print(j, tuple(min(signs[l]*C[a,j][l] for a in range(7-j))
                   for l in range(4)))
print("Global minima:", tuple(min(signs[l]*v[l] for v in C.values())
                              for l in range(4)))
for m,n,p in ((1,6,3), (3,4,19), (6,1,7), (8,9,121), (52,19,10**5)):
    direct = values(m+n,n,p)
    reconstructed = tuple(sum(comb(m+n-7,a)*comb(n,j)*(p-2)**j*v[l]
                              for (a,j),v in C.items()) for l in range(4))
    assert reconstructed == direct
    print((m,n,p), "direct H at", X, ":", direct)
```
