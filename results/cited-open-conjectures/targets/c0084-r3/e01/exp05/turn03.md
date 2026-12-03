```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product

E = (0,0,1,2)
V = [(i*s,j*t) for i,j in permutations((1,2))
                for s,t in product((1,-1),repeat=2)]

def step(h,k):
    A,B,i,j = h
    if k==0:
        return A+(i==1)-(i==-1), B+(i==2)-(i==-2), -i,j
    if k==1:
        return A,B,j,i
    return A,B,i,-j

def ell(h):
    A,B,i,j = h
    return (abs(2*A-(-1 in (i,j))) + abs(2*B-(-2 in (i,j))) +
            abs(A-B-(i in (-1,2))) + abs(A+B-(i<0)))

def parameters():
    for sector,K in ((0,16),(1,20)):
        for m,d in product(range(K+1),repeat=2):
            a,b = (1+m+d,m) if sector==0 else (1+m,1+m+d)
            yield sector,m,d,a,b

bound = max(ell((-a-1,b+1,*v)) for _,_,_,a,b in parameters() for v in V)+2
length = {E:0}
parent = {}
front = [E]
for n in range(1,bound+1):
    nxt = []
    for h in front:
        for k in range(3):
            p = step(h,k)
            if p not in length:
                length[p] = n
                parent[p] = h,k
                nxt.append(p)
    front = nxt
assert all(ell(h)==n for h,n in length.items())
print('BFS agrees with separating-wall lengths through',bound,flush=True)

@cache
def covers(h):
    if h==E:
        return frozenset()
    u,k = parent[h]
    return frozenset({u} | {p for v in covers(u)
                            if length[p:=step(v,k)]==length[u]})

def interval(x,w):
    n = length[w]-length[x]
    if n<0:
        return []
    layers = [{w}]
    for _ in range(n):
        layers.append(set().union(*(covers(h) for h in layers[-1])))
    if x not in layers[-1]:
        return []
    keep = [{x}]
    for layer in layers[-2::-1]:
        prev = keep[-1]
        keep.append({h for h in layer if not covers(h).isdisjoint(prev)})
    return keep

@cache
def keys(h):
    A,B,i,j = h
    swap = lambda c:(3-abs(c))*(1 if c>0 else -1)
    pairs = ((-i if abs(i)==1 else i,-j if abs(j)==1 else j),
             (-i if abs(i)==2 else i,-j if abs(j)==2 else j),
             (swap(i),swap(j)),(-swap(i),-swap(j)))
    return tuple(((r,k,i,j),(r,k,*pair))
                 for r,(k,pair) in enumerate(zip((B,A,A+B,A-B),pairs)))

def defects(layers):
    count = Counter()
    q = {}
    top = len(layers)-1
    for rank in range(top,-1,-1):
        for h in layers[rank]:
            q[h] = sum(count[target] for _,target in keys(h))-(top-rank)
        for h in layers[rank]:
            for k,_ in keys(h):
                count[k] += 1
    assert min(q.values())>=0
    return q

def maximal(h):
    return length[step(h,0)]<length[h]

def word(h):
    out=[]
    while h!=E:
        h,k=parent[h]
        out.append(str(k))
    return ''.join(out[::-1])

def run():
    stats = [Counter(),Counter()]
    hist = [Counter(),Counter()]
    zero_by_v = [Counter(),Counter()]
    increases = [Counter(),Counter()]
    for sector,m,d,a,b in parameters():
        x = (-a,b,1,2)
        y = step(x,1)
        z = step(y,0)
        assert maximal(x) and not maximal(y) and maximal(z)
        assert length[z]==length[y]+1==length[x]+2
        seen = set()
        for v in V:
            g = (-a-1,b+1,*v)
            w = g if maximal(g) else step(g,0)
            assert w not in seen and maximal(w)
            seen.add(w)
            s = stats[sector]
            s['tested'] += 1
            L = interval(x,w)
            if len(L)<3 or z not in L[2]:
                continue
            assert y in L[1]
            s['retained'] += 1
            q = defects(L)
            assert q[y]==q[z]
            hist[sector][q[x]] += 1
            qmax = max(q.values())
            increases[sector][qmax-q[x]] += 1
            if q[x]!=0:
                continue
            zero_by_v[sector][v] += 1
            s['qx=0'] += 1
            s['qx=0 and qy>0'] += q[y]>0
            s['qx=0 and positive somewhere'] += qmax>0
            if qmax:
                targets = {target for _,target in keys(x)}
                up = [h for layer in L[1:] for h in sorted(layer)
                      if any(k in targets for k,_ in keys(h))]
                assert len(up)==length[w]-length[x]
                if not any(maximal(h) and q[h]>0 for h in up):
                    witness = y if q[y] else next(h for h in q if q[h]>0)
                    print('COUNTEREXAMPLE sector,m,d,a,b,v,g,w:',
                          sector,m,d,a,b,v,g,w)
                    print('rank sizes',[len(layer) for layer in L])
                    for label,h in [('x',x),('w',w),('y',y),('z',z),
                                    ('witness',witness)]+[('up',h) for h in up]:
                        print(label,h,word(h),'length',length[h],
                              'length(hs0)',length[step(h,0)],
                              'up-count',q[h]+length[w]-length[h],
                              'degree',q[h]+length[w])
                    return
    for sector in range(2):
        print('sector',sector,dict(stats[sector]))
        print('qx histogram',sorted(hist[sector].items()))
        print('qx=0 counts by finite columns',sorted(zero_by_v[sector].items()))
        print('max interval defect minus qx',sorted(increases[sector].items()))

run()
```
