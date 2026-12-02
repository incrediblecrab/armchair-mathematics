```python
from base64 import b64decode
from collections import Counter
from functools import lru_cache
from heapq import heappop, heappush
from itertools import permutations
import zlib

data = "eNqFlU1u2zAQhfc6BY/AX1Fcxa7qyo4ROEUbeFMgIU1NA7hA2lV2PXtnSEmWZKsRDHihz49vZh7H2nEpuT9VEryupNO+8p5pVv9lnAkmCnwrBdcgnRPBclM6jahnJdv8evrZQRXXvY4nHV5lHcHZ7n1z3zw/ro8ISmau0P7IijV7uF+dUFEzqQuhlA6itOCjAwAd8WAPc0063hTCKS6IlcgG0E5XmSWTkUwqNImUdiPFgRKS7d/rH+t6VTeH54gwOihEuBiwiwYEipsJOzGLVZ3jdpurMrxQSkVQLTLoEyBGGyJ+t5fyFaLSFcopEQm0GXTGZzCfvtvWj5uGUFYSG4mNMGNR9LXd7vLpYuBuHd67xEbxBI5duiuQXBIYLqC9WQ4pUjlhoW4q57Xeb+vvf+5ymBwWBGDAKiqePgZ/FPEbpq03qfXagDDWtmADfiw6T8VDmioqrzefPt8dTi/Uf+yBkSA8aeWHWtbh01gZlDYGuLHQS8ewLE35QjSCzdp2Ln388rAaRmY69iI9sMPIZLpYY25qN1nY7ter+viteUG/5QW/Xd3IgmGyLMrcOQBqdIDlzqmUHky3s5fy8E7MLdMFRw7fjdrgFi2XaSCpUx92jWaNli+lTZ8pTJNWhY+GG59VKXYhtrBQHtke8Ln0qDyeOFDxpoWr8ki21TGc2tBa68lI8LEMOHCbZON239/NNt+gPOiQLkmWHVaY6CiAIQ5hcvhbvd/VL3Xzdn6e4v0TJu0alggGB5dIu9ja2XZ0aF0UOH+BbWitSn7BxXzYVXdluhuIG0h49uE6P+MVJRKXxtX2IQ5L3ZUp7xSXeKPCvFY2u339uGtSLtUVuzg4IbKVOFyi66yd63NT//566G3PoEXbIqkXGMpor8bStaNLRcfdHsqwX0XaVJCW5EJtx/rh4Q5zcfB5TchieuistFEuDLNF96qP3AKLCcIMDexHGaowRaIY3tv/2SDLtoCleI7+uwSrHP8H7NSXWA=="

S = [(c,m) for c in range(6) for m in range(16)
     if (1 <= m.bit_count() <= 2 if c < 2 else
         m.bit_count() <= 2 and not m & (1 << (c-2)))]
idx = {s:i for i,s in enumerate(S)}
actions = [[idx[(p[c] if c < 2 else 2+q[c-2],
                 sum(1 << q[k] for k in range(4) if m >> k & 1))]
            for c,m in S]
           for p in permutations(range(2)) for q in permutations(range(4))]
pair_id = {}
for i in range(48):
    for j in range(48):
        if (i,j) not in pair_id:
            k = len(set(pair_id.values()))
            pair_id.update({(a[i],a[j]):k for a in actions})
assert len(set(pair_id.values())) == 96

def expand(mask):
    return tuple(sum(1 << j for j in range(48) if mask >> pair_id[i,j] & 1)
                 for i in range(48))

J = tuple(sum(1 << j for j,(d,h) in enumerate(S) if c == d and not (m & h))
          for c,m in S)

def union_rows(bits, rows):
    out = 0
    while bits:
        bit = bits & -bits
        out |= rows[bit.bit_length()-1]
        bits ^= bit
    return out

def compose(A,B):
    return tuple(union_rows(row,B) for row in A)

def closures(R):
    return sum((r & j).bit_count() for r,j in zip(R,J))

G, names = [], []
multiplicity = 0
for row in zlib.decompress(b64decode(data)).decode().splitlines():
    mask,n,g6,u,v,m = row.split()
    G.append(expand(int(mask,16)))
    names.append((int(n),g6,int(u),int(v)))
    multiplicity += int(m)
assert multiplicity == 1393 and len(set(G)) == 52

common = tuple(map(lambda xs: __import__("functools").reduce(int.__and__,xs), zip(*G)))
s,t = idx[0,1],idx[0,2]
assert common[s] >> t & 1 and J[t] >> s & 1
print("common labeled pairs, of which join-compatible:",
      sum(x.bit_count() for x in common), closures(common))

# R(word + g) = R(word) J R(g); the Dijkstra key is the full labeled relation.
suffix = [compose(J,B) for B in G]

@lru_cache(maxsize=100000)
def append_row(row,g):
    return union_rows(row,suffix[g])

dist, word, queue = {}, {}, []
for g,R in enumerate(G):
    n = names[g][0]
    dist[R],word[R] = n,(g,)
    heappush(queue,(n,g,R))
serial = len(G)
over_bound = set()
while queue:
    n,_,R = heappop(queue)
    if n != dist[R]:
        continue
    for g,B in enumerate(G):
        m = n+names[g][0]
        T = tuple(append_row(row,g) for row in R)
        if m > 70:
            over_bound.add(T)
            continue
        if m < dist.get(T,71):
            dist[T],word[T] = m,word[R]+(g,)
            heappush(queue,(m,serial,T))
            serial += 1

# Independently replay each retained shortest word, joining in the other association.
for R,w in word.items():
    T = G[w[-1]]
    for g in reversed(w[:-1]):
        T = compose(compose(G[g],J),T)
    assert T == R and dist[R] == sum(names[g][0] for g in w)
    assert R[s] >> t & 1

print("distinct word relations:",len(dist))
print("histogram by minimum total order:",sorted(Counter(dist.values()).items()))
print("histogram by number of fragments in retained shortest words:",
      sorted(Counter(map(len,word.values())).items()))
print("unseen relations across the order cutoff:",len(over_bound-set(dist)))
print("relations with no closure:",sum(closures(R)==0 for R in dist))
print("minimum/maximum number of labeled closing pairs:",
      min(map(closures,dist)),max(map(closures,dist)))
R = min(dist,key=lambda R:(closures(R),dist[R],word[R]))
print("minimum-closure word (order, graph6, left, right):",[names[g] for g in word[R]])
R = max(dist,key=lambda R:(dist[R],len(word[R])))
print("a maximum-minimal-order word:",[names[g] for g in word[R]],
      "order",dist[R],"closing pairs",closures(R))
```
