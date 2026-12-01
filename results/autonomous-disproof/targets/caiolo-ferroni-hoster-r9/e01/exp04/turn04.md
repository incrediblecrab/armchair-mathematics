```python
from math import comb

def dual_from_columns(sizes, s):
    # Basis: e_i-e_{i+1} for 1<=i<=6, followed by v.
    cols = []
    for i,m in enumerate(sizes):
        for j in range(m):
            cols.append(tuple([int(i == k) if i < 6 else -1 for k in range(6)]
                              + [j - (s if i == 6 else 0)]))
    N = 1 << len(cols)
    basis = [(None,)*7]
    rk = [0]*N
    for A in range(1,N):
        bit = A & -A
        B = A ^ bit
        rows = basis[B]
        v = cols[bit.bit_length()-1]
        rk[A] = rk[B]
        for k in range(7):
            if v[k] == 0:
                continue
            w = rows[k]
            if w is None:
                rows = rows[:k] + (v,) + rows[k+1:]
                rk[A] += 1
                break
            v = tuple(w[k]*a-v[k]*b for a,b in zip(v,w))
        basis.append(rows)

    flats = [A for A in range(N) if all(
        A & (1<<i) or rk[A | (1<<i)] > rk[A] for i in range(len(cols)))]
    # mu[t][u] = mu(u,t); H[t] = H*(0,t), coefficient order ascending.
    mu, H = {0:{0:1}}, {0:[1]}
    for t in flats[1:]:
        p = {}
        w = (t-1) & t
        while True:
            if w in mu:
                for u,v in mu[w].items():
                    if u not in p:
                        p[u] = [0]*(rk[t]-rk[u]+1)
                    p[u][rk[w]-rk[u]] += v
            if w == 0:
                break
            w = (w-1) & t
        mu[t], H[t] = {t:1}, [0]*rk[t]
        for u,revchi in p.items():
            d = rk[t]-rk[u]
            mu[t][u] = revchi[d] = -sum(revchi)
            # Signed reversed characteristic kernel divided by x-1.
            q = 0
            for i in range(d):
                q -= revchi[i]
                k = (-1)**d*q
                for j,v in enumerate(H[u]):
                    H[t][i+j] += k*v
            assert q == revchi[d]
    P = H[N-1]
    d = len(P)-1
    g = []
    for k in range(d//2+1):
        g.append(P[k]-sum(g[j]*comb(d-2*j,k-j) for j in range(k)))
    assert P == [sum(a*comb(d-2*j,k-j) for j,a in enumerate(g)
                     if 0 <= k-j <= d-2*j) for k in range(d+1)]
    return [sum(rk[A]==r for A in flats) for r in range(rk[-1]+1)], P, g

for sizes,s in [([2]*7,-1),([2]*7,3),([1]*3+[2]*4,2),
                ([1]*6+[2],0),([1]*7,0)]:
    hist,P,g = dual_from_columns(sizes,s)
    counts = [1]
    for m in sizes:
        counts = [sum(counts[k-j] for j in range(m) if 0<=k-j<len(counts))
                  for k in range(len(counts)+m-1)]
    b = counts[s] if 0<=s<len(counts) else 0
    print("sizes,s,b:",sizes,s,b,"flats by rank:",hist,"H*:",P,"gamma:",g)
```
