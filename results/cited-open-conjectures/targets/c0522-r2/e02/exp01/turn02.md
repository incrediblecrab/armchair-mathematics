```python
import itertools as it
import random, time
from collections import Counter
import numpy as np

start = time.monotonic()
V = range(20)
E = list(it.combinations(V, 2))
idx = {e:i for i,e in enumerate(E)}
eb = [1 << i for i in range(190)]
vb = [(1<<u)|(1<<v) for u,v in E]
seed = {i for i,(u,v) in enumerate(E) if not (u < 5 <= v < 10) or (u,v)==(0,5)}
seedmask = sum(eb[i] for i in seed)
def indices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

sz = np.zeros(1<<20, np.uint8)
for j in V:
    sz[1<<j:2<<j] = sz[:1<<j]+1
half = np.flatnonzero(sz==10).astype(np.int32)
small = np.flatnonzero((sz<=8)&((sz&1)==0)).astype(np.int32)
upd, test = [], []
for b in vb:
    a = small[(small&b)==0]
    upd.append((a,a|b))
    a = a[sz[a]==8]
    test.append((a,a|b))
def drop(p,i):
    a,b = upd[i]
    p[b] -= p[a]
def witness(p,i):
    a,b = test[i]
    h = p[a]==p[b]
    return int(b[h.argmax()]) if h.any() else 0
base = np.zeros(1<<20,np.int16)
for j,c in enumerate((1,1,3,15,105,945)):
    base[sz==2*j] = c
for i in sorted(set(range(190))-seed):
    drop(base,i)
d0 = [sum(v in E[i] for i in seed) for v in V]
bridge = idx[0,5]

# A partial descent planting nine simultaneous odd-cut witnesses.
# L = {0,10,11} and R = {5,12,13}. Every lr is the only crossing
# edge of ({1,2,3,4,l}, {6,7,8,9,r}).
plant = [idx[a,t] for a in range(1,5) for t in (12,13)]
plant += [idx[b,t] for b in range(6,10) for t in (10,11)]
p0 = base.copy()
for i in plant:
    drop(p0,i)
assert p0[half].min()>0
def ei(u,v):
    return idx[min(u,v),max(u,v)]
for l in (0,10,11):
    for r in (5,12,13):
        m = sum(1<<v for v in (1,2,3,4,6,7,8,9,l,r))
        assert p0[m]==p0[m^vb[ei(l,r)]]>0
print("planted start: edges, min P10, all forced edges",
      len(seed)-len(plant),int(p0[half].min()),
      [E[i] for i in sorted(seed-set(plant)) if witness(p0,i)],flush=True)

# For s in 0..4, a partition of 10-s vertices into s+2 odd
# parts gives a potential Tutte obstruction. Leave a single edge
# across its parts. Unlike random descent this targets new witnesses.
# Use only the seed edges of each cut; the other crossing pairs
# are already absent. Discard cuts impossible at the degree floor.
rng = random.Random(7731003)
patterns = set()
def add(parts):
    cross = 0
    inc = Counter()
    for j,g in enumerate(parts):
        for h in parts[:j]:
            for u in g:
                for v in h:
                    i = ei(u,v)
                    if i in seed:
                        cross |= eb[i]
                        inc[u] += 1
                        inc[v] += 1
    if cross.bit_count()<2:
        return
    need = [v for v,n in inc.items() if d0[v]-n<12]
    if (len(need)<=2 and all(d0[v]-inc[v]>=11 for v in need)
        and (len(need)!=2 or cross & eb[ei(*need)])):
        patterns.add(cross)
for six in it.combinations(V,6):
    add([(v,) for v in six])
shapes = [(5,5),(3,7),(5,3,1),(3,3,3),(5,1,1,1),(3,3,1,1),(3,1,1,1,1)]
for _ in range(140000):
    shape = rng.choice(shapes)
    n = sum(shape)
    if rng.random()<.30:
        verts = rng.sample(V,n)
    else:
        # Put many free A-B nonedges across parts, not within a part.
        a = rng.randint(1,min(5,shape[0]))
        b = rng.randint(1,min(5,n-shape[0]))
        verts = rng.sample(range(5),a)+rng.sample(range(10,20),shape[0]-a)
        rest = rng.sample(range(5,10),b)
        rest += rng.sample([v for v in V if v not in verts+rest],n-shape[0]-b)
        rng.shuffle(rest)
        verts += rest
    parts=[]
    j=0
    for k in shape:
        parts.append(verts[j:j+k])
        j+=k
    add(parts)
patterns = sorted(patterns)
print("degree-feasible distinct cut masks:",len(patterns),flush=True)

def typ(i):
    return ''.join('A' if v<5 else 'B' if v<10 else 'T' for v in E[i])
def run(trial):
    rng = random.Random(704381+trial)
    planted = trial%2
    deleted = set(plant if planted else ())
    p = (p0 if planted else base).copy()
    live = seedmask ^ sum(eb[i] for i in deleted)
    deg = d0.copy()
    for i in deleted:
        for v in E[i]:
            deg[v]-=1
    known = eb[bridge]
    if planted:
        for l in (0,10,11):
            for r in (5,12,13):
                known |= eb[ei(l,r)]
    def cut(i):
        nonlocal live,known
        if known&eb[i] or min(deg[v] for v in E[i])<=12:
            return False
        if witness(p,i):
            known |= eb[i]
            return False
        drop(p,i)
        live ^= eb[i]
        deleted.add(i)
        for v in E[i]:
            deg[v]-=1
        return True

    while True:
        choice = None
        best = -1.e20
        for pat in rng.choices(patterns,k=1300):
            active = live & pat
            c = active.bit_count()
            if c<=1 or c>13 or (active&known).bit_count()>1:
                continue
            if active&known:
                continue  # would deliberately plant a witness we already know
            ids = list(indices(active))
            inc = Counter(v for i in ids for v in E[i])
            need = [v for v,n in inc.items() if deg[v]-n<12]
            if len(need)>2 or any(deg[v]-inc[v]<11 for v in need):
                continue
            opts = [i for i in ids if all(v in E[i] for v in need)]
            if not opts:
                continue
            target = rng.choice(opts)
            score = -c + 1.4*(typ(target) in ('AT','BT')) + 3*rng.random()
            if score>best:
                choice=(ids,target)
                best=score
        if choice is None:
            cand = [i for i in indices(live & ~known) if min(deg[v] for v in E[i])>12]
            if not cand:
                break
            i = max(cand,key=lambda i: min(deg[v] for v in E[i])+4*rng.random())
            cut(i)
        else:
            ids,target=choice
            rng.shuffle(ids)
            for i in ids:
                if i!=target and not cut(i):
                    break
            else:
                assert witness(p,target)
                known |= eb[target]

    ws = {i:witness(p,i) for i in indices(live)}
    rem = [i for i,w in ws.items() if not w]
    assert p[half].min()>0 and min(deg)>=12
    assert all(min(deg[v] for v in E[i])==12 for i in rem)
    assert all(p[w]==p[w^vb[i]]>0 and p[((1<<20)-1)^w]>0 for i,w in ws.items() if w)
    return rem,ws,deleted,deg,p

best=(999,0)
hist=[Counter(),Counter()]
for trial in range(600):
    if trial and time.monotonic()-start>235:
        break
    rem,ws,deleted,deg,p=run(trial)
    hist[trial%2][len(rem)]+=1
    key=(len(rem),-len(ws))
    if key<best:
        best=key
        cert=(trial,sorted(E[i] for i in deleted),
              sorted((E[i],w) for i,w in ws.items() if w))
        print("best trial, removable, forced by type, degrees, minP:",
              trial,len(rem),dict(Counter(typ(i) for i,w in ws.items() if w)),
              sorted(Counter(deg).items()),int(p[half].min()),flush=True)
        if not rem:
            sample=None
            break
        q=p.copy()
        drop(q,rem[0])
        sample=(E[rem[0]],int(q[half].min()),int(np.count_nonzero(q[half])))
print("histograms unplanted/planted:",[sorted(h.items()) for h in hist])
print("best (trial, deleted from seed, forced edges with residual masks):",cert)
print("removable example (edge, minP after deletion, positive half-sets):",sample)
```
