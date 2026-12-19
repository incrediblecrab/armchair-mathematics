```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product

# (A,B,i,j) is translation (A,B) followed in the product by the
# signed permutation with columns e_i,e_j, where e_{-k}=-e_k.
E = (0, 0, 1, 2)
V = [(i*s, j*t) for i,j in permutations((1,2))
                 for s,t in product((1,-1), repeat=2)]
def step(h, k):
    A,B,i,j = h
    if k == 0:
        return A+(i==1)-(i==-1), B+(i==2)-(i==-2), -i, j
    if k == 1:
        return A,B,j,i
    return A,B,i,-j

N = 12
length = {E:0}
parent = {}
front = [E]
for d in range(6*N+12):
    nxt = []
    for h in front:
        for k in range(3):
            p = step(h,k)
            if p not in length:
                length[p] = d+1
                parent[p] = (h,k)
                nxt.append(p)
    front = nxt

def word(h):
    ks = []
    while h != E:
        h,k = parent[h]
        ks.append(str(k))
    return ''.join(reversed(ks))

@cache
def covers(h):
    if h == E:
        return frozenset()
    u,k = parent[h]
    # Delete the last letter, or delete one in the reduced prefix.
    return frozenset({u} | {p for v in covers(u)
                            if length[p := step(v,k)] == length[u]})

def interval(x,w):
    m = length[w]-length[x]
    if m < 0:
        return []
    layers = [{w}]
    for _ in range(m):
        layers.append(set().union(*(covers(h) for h in layers[-1])))
    if x not in layers[-1]:
        return []
    out = [{x}]
    for layer in layers[-2::-1]:
        out.append({h for h in layer if not covers(h).isdisjoint(out[-1])})
    return out

@cache
def reflected(i,j):
    def swap(k):
        return (3-abs(k))*(1 if k>0 else -1)
    return ((-i if abs(i)==1 else i, -j if abs(j)==1 else j),
            (-i if abs(i)==2 else i, -j if abs(j)==2 else j),
            (swap(i),swap(j)), (-swap(i),-swap(j)))

def keys(h):
    A,B,i,j = h
    for r,(inv,R) in enumerate(zip((B,A,A+B,A-B),reflected(i,j))):
        yield (r,inv,i,j), (r,inv,*R)

def degrees(layers):
    # For each of the four mirror directions the tangential coordinate
    # is fixed; the finite part must differ by the indicated reflection.
    buckets = defaultdict(list)
    top = len(layers)-1
    q = {}
    for rank in range(top,-1,-1):
        for h in layers[rank]:
            q[h] = sum(len(buckets.get(k,())) for _,k in keys(h))-(top-rank)
        if rank:
            for h in layers[rank]:
                for k,_ in keys(h):
                    buckets[k].append(h)
    x, = layers[0]
    neighbors = sorted((p for _,k in keys(x) for p in buckets.get(k,())),
                       key=lambda p:(length[p],p))
    assert len(neighbors) == len(set(neighbors)) == q[x]+top
    assert min(q.values()) >= 0
    return q,neighbors

def maximal(h):
    return length[step(h,0)] < length[h]

def search():
    stats = Counter()
    margin = Counter()
    examples = {}
    for a,b in sorted(product(range(1,N+1),range(N+1)),
                      key=lambda ab:(max(ab),sum(ab),ab)):
        x = (-a,b,1,2)
        y = step(x,1)
        z = step(y,0)
        assert maximal(x) and length[z] == length[y]+1 == length[x]+2
        seen = set()
        for v in V:
            g = (-a-1,b+1,*v)
            w = g if maximal(g) else step(g,0)
            if w in seen:
                continue
            seen.add(w)
            stats['distinct (x,w)'] += 1
            L = interval(x,w)
            if len(L)<3 or z not in L[2]:
                continue
            stats['retained'] += 1
            q,up = degrees(L)
            assert q[y] == q[z] and not maximal(y)
            eligible = [p for p in up if maximal(p)]
            blockers = [p for p in eligible if q[p]>0]
            witness = y if q[y] else next((p for layer in L for p in sorted(layer)
                                           if q[p]>0),None)
            stats['qx=0'] += q[x]==0
            stats['qx=0, qy>0'] += q[x]==0 and q[y]>0
            stats['qx=0, positive somewhere'] += q[x]==0 and witness is not None
            if q[x]==0 and witness is not None:
                margin[len(blockers)] += 1
                examples.setdefault(len(blockers),(a,b,v,w,q[y],blockers))
                if not blockers:
                    print('COUNTEREXAMPLE a,b,v,g,w:',a,b,v,g,w)
                    print('ranks of [x,w]:',[len(layer) for layer in L])
                    for name,h in [('x',x),('w',w),('y',y),('z',z),('witness',witness)]:
                        print(name,h,'word',word(h),'length',length[h],
                              'length(hs0)',length[step(h,0)],'degree',q[h]+length[w])
                    print('ALL upward reflection neighbors of x: (map,length,maximal,degree)')
                    for p in up:
                        print(p,length[p],maximal(p),length[w]+q[p])
                    return
    print('box 1<=a<=%d, 0<=b<=%d'% (N,N),dict(stats))
    print('number of positive eligible neighbors when qx=0 but positive somewhere:',
          sorted(margin.items()))
    print('first example per blocker count:',sorted(examples.items())[:5])

search()
```
