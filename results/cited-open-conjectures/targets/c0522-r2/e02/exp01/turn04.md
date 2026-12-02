```python
from itertools import combinations
from collections import Counter
import random, time
import numpy as np

start = time.monotonic()
V = range(20)
E = list(combinations(V, 2))
idx = {e:i for i,e in enumerate(E)}
seed = {i for i,(u,v) in enumerate(E)
        if not (u < 5 <= v < 10) or (u,v) == (0,5)}
bits = [(1<<u)|(1<<v) for u,v in E]
full = (1<<20)-1
sz = np.zeros(1<<20,np.uint8)
for j in V:
    sz[1<<j:2<<j] = sz[:1<<j]+1
half = np.flatnonzero(sz==10).astype(np.int32)
small = np.flatnonzero((sz<=8)&((sz&1)==0)).astype(np.int32)
upd, test = [], []
for b in bits:
    x = small[(small&b)==0]
    upd.append((x,x|b))
    x = x[sz[x]==8]
    test.append((x,x|b))
def drop(p,i):
    a,b = upd[i]
    p[b] -= p[a]
def witness(p,i):
    a,b = test[i]
    h = p[b]==p[a]
    return int(b[h.argmax()]) if h.any() else 0
base = np.zeros(1<<20,np.int16)
for j,c in enumerate((1,1,3,15,105,945)):
    base[sz==2*j] = c
for i in sorted(set(range(190))-seed):
    drop(base,i)
def state(d):
    p = base.copy()
    for i in sorted(d):
        drop(p,i)
    return p
def ids(pairs):
    return {idx[tuple(sorted(e))] for e in pairs}
def vertices(m):
    return [v for v in V if m>>v&1]

largeplant = ids([(a,t) for a in range(1,5) for t in (12,13)] +
                 [(b,t) for b in range(6,10) for t in (10,11)])
p = state(largeplant)
bad = half[p[half]==0]
s = int(bad[0])
print("rejected plant: bad ten-sets, first bad set, complement P:",
      len(bad), vertices(s), int(p[full^s]), flush=True)

# These are partial deletions from the same seed, not alternative graph families.
# For the double bridge start both ten-vertex blocks have a unique perfect
# matching; an untouched complete join allows subsequent deletions across it.
smallplant = ids([(a,12) for a in range(1,5)]+[(b,10) for b in range(6,10)])
dual = ids([(u,v) for u in range(10,15) for v in range(15,20) if (u,v)!=(10,15)])
unique = ids([(o+1,o+2) for o in (0,5,10,15)]+[(o+1,o+3) for o in (0,5,10,15)])
starts = [set(),smallplant,dual,dual|unique]
for d in starts:
    p = state(d)
    m = int(p[half].min())
    assert m>0
    print("start: deleted, minP, forced:",len(d),m,
          [E[i] for i in sorted(seed-d) if witness(p,i)],flush=True)

def typ(i):
    return ''.join('A' if v<5 else 'B' if v<10 else 'T' for v in E[i])
def descend(d,rng,mode):
    d = set(d)
    p = state(d)
    live = seed-d
    missing = [0]*20
    deg = [0]*20
    for i,(u,v) in enumerate(E):
        if i in live:
            deg[u]+=1
            deg[v]+=1
        else:
            missing[u] |= 1<<v
            missing[v] |= 1<<u
    blocked = {}
    perm = list(range(10,20))
    rng.shuffle(perm)
    cell = [0]*5 + [1]*5 + [0]*10
    for j,u in enumerate(perm):
        cell[u] = 2+j//5
    noise = rng.uniform(.7,4.0)
    while True:
        opts = [i for i in sorted(live) if i not in blocked and
                all(deg[v]>12 for v in E[i])]
        if not opts:
            break
        def score(i):
            u,v = E[i]
            common = (missing[u]&missing[v]).bit_count()
            slack = min(deg[u],deg[v])-12
            if mode==0: z = 1.4*common+.3*slack
            elif mode==1: z = slack
            elif mode==2: z = 4*(cell[u]==cell[v])+.5*common
            elif mode==3: z = 4*((cell[u]^cell[v])==2)+.4*common
            elif mode==4: z = 5*(u<10<=v)+.8*common
            else:
                # Favor similar missing neighborhoods of same-side vertices
                # after adding the proposed nonedge.
                z = sum((missing[w]&missing[u]).bit_count()**2/24
                        for w in vertices(missing[v]))
                z += sum((missing[w]&missing[v]).bit_count()**2/24
                         for w in vertices(missing[u]))
            return z + noise*rng.random()
        i = max(opts,key=score)
        w = witness(p,i)
        if w:
            blocked[i]=w
            continue
        drop(p,i)
        u,v = E[i]
        deg[u]-=1
        deg[v]-=1
        missing[u] |= 1<<v
        missing[v] |= 1<<u
        live.remove(i)
        d.add(i)
    assert min(deg)>=12 and p[half].min()>0
    ws = {i:blocked.get(i) or witness(p,i) for i in sorted(live)}
    rem = [i for i,w in ws.items() if not w]
    assert all(any(deg[v]==12 for v in E[i]) for i in rem)
    assert all(p[w]==p[w^bits[i]]>0 and p[full^w]>0 for i,w in ws.items() if w)
    return (len(rem),-len(live)),frozenset(d),ws,rem,p,deg

rng = random.Random(34970456)
elite = []
best = (191,0)
hist = Counter()
for trial in range(900):
    if trial and time.monotonic()-start>225:
        break
    if trial<8 or trial%8==0:
        d = starts[trial%4 if trial<8 else rng.randrange(4)]
    else:
        old = rng.choice(elite)[1]
        restore = rng.choice((3,4,6,9,13,19,25))
        d = old-set(rng.sample(sorted(old),min(restore,len(old))))
        if trial%11==0:
            d = d & rng.choice(elite)[1]
    key,d,ws,rem,p,deg = descend(d,rng,rng.randrange(6))
    hist[key[0]]+=1
    if all(other!=d for _,other in elite):
        elite.append((key,d))
        elite.sort(key=lambda t:t[0])
        if len(elite)>24:
            elite.pop()
    if key<best:
        best = key
        q = p.copy()
        sample = None
        if rem:
            drop(q,rem[0])
            sample = (E[rem[0]],int(q[half].min()),int(np.count_nonzero(q[half])))
        record = (trial, [hex(sum(1<<v for v in V if v!=u and
                                   idx[tuple(sorted((u,v)))] in ws)) for u in V],
                  [(E[i],hex(w)) for i,w in ws.items() if w],sample)
        print("best trial, removable, forced by type, degrees, minP:",
              trial,len(rem),dict(Counter(typ(i) for i,w in ws.items() if w)),
              sorted(Counter(deg).items()),int(p[half].min()),flush=True)
        if not rem:
            break
print("terminal histogram (removable: runs):",sorted(hist.items()))
print("best (trial, adjacency row masks for 0..19, forced-edge residual masks, "
      "sample removable edge with post-deletion minP and positive count):",record)
```
