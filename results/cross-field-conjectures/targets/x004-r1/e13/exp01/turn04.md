```python
from collections import Counter
from itertools import permutations, product, combinations

# Independent certificate pass. Use bit masks for residual sets and express
# gains as signed multisets of actual picks and common-tail continuations.
def graph(p, q, h, southeast_parity):
    P = tuple(range(p))
    T = tuple(range(h)) + tuple(range(p, p+q-h))
    K = p+q-h
    def mask(xs):
        return sum(1 << x for x in xs)
    states = list(product(permutations(P), permutations(T)))
    adj = {s: [] for s in states}
    def trace(s, rem, i):
        turn = i
        out = Counter()
        while True:
            ranks = tuple(tuple(x for x in r if (rem >> x) & 1) for r in s)
            if not ranks[turn]:
                out[(1, i, turn, rem, ranks)] += 1
                return out
            x = ranks[turn][0]
            if turn == i:
                out[(0, x)] += 1
            rem ^= 1 << x
            turn ^= 1
    def terms(d):
        return tuple(sorted((k,v) for k,v in d.items() if v))
    for s in states:
        for i in (0,1):
            a,b = s[i],s[1-i]
            for k in range(len(a)-1):
                pair = set(a[k:k+2])
                j = next((ix for ix,x in enumerate(b) if x in pair), None)
                if j is None:
                    continue
                rem = ((1<<K)-1) & ~(mask(a[:k]) | mask(b[:j]))
                assert (rem & mask(pair)) == mask(pair)
                if (12-rem.bit_count()-southeast_parity)%2 != i:
                    continue
                nb = list(s)
                nb[i] = a[:k] + a[k:k+2][::-1] + a[k+2:]
                nb = tuple(nb)
                d = trace(nb, rem, i)
                d.subtract(trace(s, rem, i))
                sig = terms(d)
                if sig:
                    adj[s].append((nb,i,k,sig))
    # Unlike the first pass, derive both directed edge labels independently.
    for s, edges in adj.items():
        for nb,i,k,sig in edges:
            assert (s,i,k,tuple((a,-v) for a,v in sig)) in adj[nb]
    return adj

def shortest_certificate(path):
    for size in range(2,len(path)+1):
        for i in (0,1):
            es = [e for e in path if e[1]==i]
            for sub in combinations(es,size):
                total = Counter()
                for e in sub:
                    total.update(dict(e[3]))
                if all(v==0 for v in total.values()):
                    return size
    return 0

def audit(adj):
    hist = Counter()
    for root in adj:
        def dfs(s, seen, path):
            for e in adj[s]:
                v = e[0]
                if v == root:
                    tour = path+(e,)
                    if len(tour) >= 4:
                        hist[len(tour),shortest_certificate(tour)] += 1
                elif v > root and v not in seen and len(path) < 7:
                    dfs(v,seen|{v},path+(e,))
        dfs(root,{root},())
    return hist

cert = Counter()
by_dim = {}
nmodels = nstates = nedges = 0
for p,q in product(range(1,5),repeat=2):
    if p+q>6:
        continue
    for h in range(1,min(p,q)+1):
        for par in (0,1):
            a = graph(p,q,h,par)
            nmodels += 1
            nstates += len(a)
            nedges += sum(map(len,a.values()))//2
            hist = audit(a)
            cert.update(hist)
            if hist:
                by_dim[p,q,h,par] = dict(sorted(hist.items()))
print("models, states, undirected nonzero edges:", nmodels,nstates,nedges)
print("(length, minimum number of same-mover edges summing to zero):",dict(sorted(cert.items())))
print("Nonempty cycle histograms by (p,q,h,SE parity):", by_dim)
assert (nmodels,nstates,nedges)==(40,842,598)
assert {n:sum(v for (k,_),v in cert.items() if k==n) for n in (4,6,8)}=={4:96,6:16,8:8}
assert not any(size==0 for _,size in cert)
```
