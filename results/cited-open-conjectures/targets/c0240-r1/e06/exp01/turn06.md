```python
from itertools import combinations
from random import Random

cases = [
    (8, (0,1,2,3,4,5,6)),
    (9, (0,1,2,3,4,5,6)), (9, (0,1,2,3,4,6,7)),
    (10, (0,1,2,3,4,5,6)), (10, (0,1,2,3,4,5,7)),
    (10, (0,1,2,3,5,6,7)), (11, (0,1,2,3,4,5,6)),
    (12, (0,1,2,3,6,7,8)), (12, (0,1,2,4,5,8,9)),
    (12, (0,1,3,4,6,7,9)), (14, (0,1,2,3,7,8,9)),
    (15, (0,1,2,5,6,10,11)), (16, (0,1,2,3,8,9,10)),
    (16, (0,1,4,5,8,9,12)), (18, (0,1,2,3,9,10,11)),
    (18, (0,1,2,6,7,12,13)), (20, (0,1,2,3,10,11,12)),
    (21, (0,1,2,7,8,14,15))
]

# Independently certify the global bound, not just the anchored clique number.
# Color an omission by the XOR of its columns. Compatible omissions have
# different colors if the seven columns in every host are independent.
def span(cols):
    A = [0]
    for v in cols:
        A += [x ^ v for x in A]
    return set(A)

def certificate(n,D,seed):
    rng = Random(seed)
    H = [tuple((s+x)%n for x in D) for s in range(n)]
    containing = [tuple(h for h in H if i in h) for i in range(n)]
    for restart in range(32):
        col = [rng.randrange(1,128) for _ in range(n)]
        for step in range(600):
            bad = [h for h in H if len(span(col[i] for i in h)) != 128]
            if not bad:
                # Normalize the columns on D to 1,2,4,...,64.
                V = [0]
                for i in D:
                    V += [x ^ col[i] for x in V]
                coords = {v:i for i,v in enumerate(V)}
                norm = [coords[x] for x in col]
                assert [norm[i] for i in D] == [1<<j for j in range(7)]
                for h in H:
                    assert span(norm[i] for i in h) == set(range(128))
                return tuple(norm[i] for i in range(n) if i not in D)
            i = rng.choice(rng.choice(bad))
            if step % 17 == 16:
                col[i] = rng.randrange(1,128)
                continue
            cost = [0]*128
            for h in containing[i]:
                for v in span(col[j] for j in h if j != i):
                    cost[v] += 1
            best = min(cost[1:])
            col[i] = rng.choice([v for v in range(1,128) if cost[v] == best])
    return None

found = checks = 0
for j,(n,D) in enumerate(cases):
    extra = certificate(n,D,700+j)
    print("n =", n, "D =", D, "columns on the complement =", extra, flush=True)
    if extra is not None:
        found += 1
        checks += n

# Counts are visits by run template, not distinct isomorphism classes.
counts = [
    (29,24,24),(2247,372,1236),(91,60,168),(5,5,13),(6,0,0),(7,0,0),
    (592,14,14),(392,14,14),(262,54,118),(91,18,18),(135,0,0),(199,0,0),
    (21423,0,0),(12597,28,28),(7607,0,0),(6649,56,128),(6051,0,0),
    (8721,0,0),(205920+31440+2924+101+1,288,288)
]
print("templates; valid pair visits; surviving pair visits; refined model visits:",
      len(counts), *map(sum,zip(*counts)))
print("Certified representatives:",found,"of",len(cases),
      "; translated bases checked:",checks,
      "; nonempty subset XORs checked:",127*checks)
```
