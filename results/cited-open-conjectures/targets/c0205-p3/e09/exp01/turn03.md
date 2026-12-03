```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import numpy as np

# Can ANY omitted shore witness at least five of the ten heavy arcs?
# A ten-critical completion must have such a shore, in one orientation.
V = range(7)
F = 127
B = [tuple(i for i in V if u >> i & 1) for u in range(128)]
pc = np.array([len(z) for z in B], dtype=np.int8)
choices = [tuple(u for u in range(128) if i not in B[u] and len(B[u]) == 3-(i<3))
           for i in V]
perms = [g+h for g in permutations(range(3)) for h in permutations(range(3,7))]
maps = [[sum(1 << p[i] for i in z) for z in B] for p in perms]
seen = set()
reps = []
for a in product(*choices[:3]):
    if a in seen:
        continue
    orbit = set()
    for p,m in zip(perms,maps):
        z = [0]*3
        for i in range(3):
            z[p[i]] = m[a[i]]
        orbit.add(tuple(z))
    seen.update(orbit)
    reps.append((a,len(orbit)))
assert sum(w for _,w in reps) == 15**3

ng = np.array(list(product(*choices[3:])),dtype=np.uint8).T.copy()
M = ng.shape[1]
assert M == 20**4
base = np.stack([4-((ng>>j)&1).sum(axis=0,dtype=np.int8) for j in V])
entry = np.zeros((128,M),dtype=np.int8)
slots = np.zeros((128,M),dtype=np.int8)
out = np.zeros((16,M),dtype=np.uint8)
for t in range(1,16):
    v = t & -t
    out[t] = out[t^v] | ng[v.bit_length()-1]
for u in range(1,128):
    v = u & -u
    slots[u] = slots[u^v] + base[v.bit_length()-1]
    for i in range(3,7):
        if i not in B[u]:
            entry[u] += (ng[i-3] & u)!=0

def refine(a):
    pred = [sum(1<<i for i in V if a[i]>>j&1) for j in V]
    d = tuple(4-len(B[v]) for v in pred)
    pos = sum(1<<i for i in V if d[i])
    dem = {}
    inc = [0]*128
    for u in range(1,128):
        v = u & -u
        inc[u] = inc[u^v] | pred[v.bit_length()-1]
        r = 3-(inc[u] & ~u).bit_count()
        if r>0:
            s = pos & u
            dem[s] = max(dem.get(s,0),r)
    Q = []
    for s,r in sorted(dem.items(),key=lambda z:(z[0].bit_count(),-z[1],z[0])):
        if not any((s&t)==t and k>=r for t,k in Q):
            Q.append((s,r))
    return d,tuple(Q)

@lru_cache(maxsize=60000)
def upper(d,Q):
    # Assign every distinct witnessed arc to a witnessing quota, and to
    # one of the d[j] heavy slots of its head. Relax all other constraints.
    heads = [j for j in V for _ in range(d[j])]
    jobs = []
    for s,r in Q:
        z = B[s]
        E = sum(d[j] for j in z)
        assert E >= r
        if E-1 > min(4,len(z))*(r-1):
            continue
        eligible = {j for j in z if all(d[i]-(i==j)<=r-1 for i in z)}
        cap = r if E==r else r-1
        jobs.extend([[k for k,j in enumerate(heads) if j in eligible]]*cap)
    mate = [-1]*10
    def add(i,taken):
        for j in jobs[i]:
            if j in taken:
                continue
            taken.add(j)
            if mate[j]<0 or add(mate[j],taken):
                mate[j]=i
                return True
        return False
    return sum(add(i,set()) for i in range(len(jobs)))

stats = Counter()
refined = Counter()
high = {}
for t,(g,w) in enumerate(reps,1):
    gd = np.array([sum((v>>j)&1 for v in g) for j in V],dtype=np.int8)
    d = base-gd[:,None]
    ok = d.min(axis=0)>=0
    stats["marginal"] += w*int(ok.sum())
    go = [0]*8
    for u in range(1,8):
        v = u & -u
        go[u] = go[u^v] | g[v.bit_length()-1]
    for u in range(1,128):
        need = 3-(u&7).bit_count()
        extra = go[u&7] & (F^u)
        if extra.bit_count()<need:
            ok &= pc[(out[u>>3] | extra) & (F^u)]>=need
    stats["fan"] += w*int(ok.sum())

    capsum = np.zeros(M,dtype=np.int16)
    headmask = np.zeros(M,dtype=np.uint8)
    for u in range(1,128):
        b0 = sum(bool(g[i]&u) for i in range(3) if i not in B[u])
        if b0>=3:
            continue
        r = (3-b0)-entry[u]
        E = slots[u]-sum((v&u).bit_count() for v in g)
        ok &= E>=r
        # A broken quota has r distinct entering tails before deletion,
        # only r-1 after. Each surviving tail supplies at most four arcs.
        can = (r>0) & (E>=r) & (E<=1+(r-1)*min(4,len(B[u])))
        capsum += np.where(can,np.where(E==r,r,r-1),0)
        headmask |= np.where(can,np.uint8(u),np.uint8(0))
    stats["enough_arc_slots"] += w*int(ok.sum())
    heads_cap = sum(np.where((headmask>>j)&1,d[j],0) for j in V)
    hit = np.flatnonzero(ok & (capsum>=5) & (heads_cap>=5))
    stats["need_refinement"] += w*len(hit)
    for h in hit:
        a = g+tuple(int(v) for v in ng[:,h])
        ds,Q = refine(a)
        score = upper(ds,Q)
        refined[score] += w
        if score>=5:
            sig = min((tuple(ds[i] for i in sorted(V,key=p.__getitem__)),
                       tuple(sorted((m[s],r) for s,r in Q)))
                      for p,m in zip(perms,maps))
            high.setdefault(sig,(score,a,ds,Q))
    if t%12==0:
        print("gate orbits completed",t,"of",len(reps),"high types",len(high),flush=True)

print("gate orbits",len(reps),"labeled shores exhausted",sum(w for _,w in reps)*M)
print("labeled shore stages",dict(stats))
print("one-shore witness upper bounds among all requiring refinement",sorted(refined.items()))
print("types with upper bound >=5 up to gate-preserving quota relabeling",len(high))
for z in sorted(high.values(),reverse=True)[:30]:
    print(z)
```
