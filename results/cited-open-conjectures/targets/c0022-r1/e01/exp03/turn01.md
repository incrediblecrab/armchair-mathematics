```python
from math import comb
from fractions import Fraction as Q
from collections import Counter
import numpy as np

def eigenmatrix(n, r):
    return np.array([
        [sum((-1)**t * comb(j, t) * comb(r-j, h-t) * comb(n-r-j, h-t)
             for t in range(max(0, h-r+j), min(h, j)+1))
         for h in range(r+1)] for j in range(r+1)], dtype=object)

def distance_layers(B):
    adj = [{h for h, v in enumerate(row) if v} for row in B]
    seen = [{0}, set()]
    layers = [[0]]
    while True:
        side = len(layers) % 2
        nxt = set.union(*(adj[h] for h in layers[-1])) - seen[side]
        if not nxt:
            break
        seen[side].update(nxt)
        layers.append(sorted(nxt))
    if sum(map(len, seen)) != 2 * len(B):
        return "disconnected", None, None
    c = [0]
    for prev, cur in zip(layers, layers[1:]):
        inward = {sum(B[h][a] for a in prev) for h in cur}
        if len(inward) != 1:
            return "not DR", None, None
        c.append(inward.pop())
    # All steps switch sheets, so a_i=0 and b_i=k-c_i. Permutations
    # of the ground set and a sheet swap are transitive on vertices.
    return "DR", layers, c

status, diam, eligible_types, winners = Counter(), Counter(), Counter(), Counter()
exceptional, examples, hits = [], {}, []
for r in range(1, 23):
    for n in range(2*r, 2*r+33):
        P = eigenmatrix(n, r)
        v = comb(n, r)
        m = np.array([comb(n,j)-(comb(n,j-1) if j else 0)
                      for j in range(r+1)], dtype=object)
        # Johnson orthogonality: P^{-1}[h,j] = P[j,h] m_j/(v k_h).
        left = P.T * m
        divisor = (v * P[0])[:, None]
        for s in range(1, r+1):
            numer = (left * P[:, s]) @ P
            assert np.all(numer % divisor == 0)
            B = (numer // divisor).tolist()
            k = P[0, s]
            assert all(min(row) >= 0 and sum(row) == k for row in B)
            st, L, c = distance_layers(B)
            status[st] += 1
            if st != "DR":
                continue
            d = len(L)-1
            diam[d] += 1
            if d < 5:
                continue
            eligible_types[n-2*r, r-s] += 1
            if (n-2*r, r-s) != (1, 0):
                exceptional.append((n,r,s,d))
            eig, eps, j = max((e*P[a,s], e, a)
                              for a in range(r+1) for e in (-1, 1)
                              if (e,a) != (1,0))
            u = [eps**i * Q(sum(P[j,h] for h in layer),
                              sum(P[0,h] for h in layer))
                 for i, layer in enumerate(L)]
            assert u[0] == 1 and u[1] == Q(eig,k)
            for i in range(d+1):
                assert eig*u[i] == ((c[i]*u[i-1] if i else 0)
                                    + ((k-c[i])*u[i+1] if i < d else 0))
            F = {i: i*i*(1-u[1])/(1-u[i]) for i in range(d//2+1,d+1)}
            win = tuple(d-i for i in F if F[i] == max(F.values()))
            winners[win] += 1
            interior = max(range(d//2+1, d-1), key=F.get)
            def gap(a, b):
                return a.numerator*b.denominator-b.numerator*a.denominator
            gaps = [gap(F[interior], F[a]) for a in (d-1,d)]
            cert = dict(n=n,r=r,s=s,d=d,k=k,theta=eig,eps=eps,j=j,
                        i=interior, scores=list(map(str,(F[interior],F[d-1],F[d]))),
                        cleared_gaps=gaps)
            if min(gaps) > 0:
                hits.append(dict(cert,layers=L,c=c,cosines=list(map(str,u))))
            if r in (2, 5, 22) and (n-2*r,r-s)==(1,0):
                examples[r] = cert

print("Range: 1<=r<=22, 2r<=n<=2r+32, 1<=s<=r")
print("Counts:", dict(status), "DR by diameter:", sorted(diam.items()))
print("Eligible by (n-2r,r-s):", eligible_types.most_common(35))
print("Non-doubled-Odd eligible:", len(exceptional), exceptional[:40])
print("Maximizing offsets d-i:", dict(winners))
print("Example certificates:", list(examples.values()))
print("Strict hits:", len(hits), hits[:2])
```
