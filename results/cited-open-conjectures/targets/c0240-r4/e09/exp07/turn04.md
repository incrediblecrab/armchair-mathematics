```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
import numpy as np

N, F = 8192, 8191
J = np.arange(N)
def rot(x, i):
    return ((x << i) | (x >> (13-i))) & F
def canonical(x):
    return min(rot(x,i) for i in range(13))

pc = np.array([x.bit_count() for x in range(N)], dtype=np.uint8)
power = np.array([1 << d for d in range(27)], dtype=np.int32)
lines = [rot(523,i) for i in range(13)]
has = np.array([any(x & l == l for l in lines) for x in range(N)])
block = ~has[::-1]
six = list(map(int,J[block & ~has & (pc==6)]))
assert len(six)==234 and set(pc[block & ~has])=={6,7}
s = np.array(six)
adj = [sum(1<<j for j,y in enumerate(six) if not x&y) for x in six]

def unions(x):
    u = np.zeros(N,dtype=np.uint16)
    for i in range(13):
        b = 1<<i
        u[b:2*b] = u[:b] | rot(x,i)
    return u

cs = [1] + [1 | (1<<d) for d in range(1,7)]
es = [e for e in range(1,N) if e.bit_count()<=3 and e==canonical(e)]
cu = {c:unions(c) for c in cs}
cu1 = {c:unions(rot(c,1)) for c in cs}
def weights(a,c,e,ua):
    j,k = J & (F^e), J & e
    w = power[26-pc[ua[j]|cu1[c][k]]-pc[ua[k]|cu[c][j]]]
    for i in range(13):
        t = w.reshape(-1,2,1<<i)
        t[:,0] -= t[:,1]
    assert w.min()>=0 and w.sum()==1<<26
    assert w[1::2].sum()==1<<(26-a.bit_count()-c.bit_count())
    return w

def optimize(w):
    delta = list(map(int,w[s]-w[F^s]))
    active = sum(1<<i for i,g in enumerate(delta) if g>0)
    @lru_cache(None)
    def solve(v):
        if not v:
            return 0,0
        b = v & -v
        comp = front = b
        while front:
            t = front & -front
            front ^= t
            h = adj[t.bit_length()-1] & v & ~comp
            comp |= h
            front |= h
        if comp!=v:
            a,x = solve(comp)
            b,y = solve(v^comp)
            return a+b,x|y
        i = max((i for i in range(len(six)) if v>>i&1),
                key=lambda i:(adj[i]&v).bit_count())
        bit = 1<<i
        a,x = solve(v & ~(bit|adj[i]))
        take = a+delta[i],x|bit
        if not (v&adj[i]):
            return take
        skip = solve(v^bit)
        return take if take[0]>=skip[0] else skip
    gain,chosen = solve(active)
    solve.cache_clear()
    line = int(w[has].sum())
    base = line+int(w[F^s].sum())
    return base+gain, line, base, active, chosen

records = defaultdict(list)
def test(group,a,c,e,ua,always=False):
    w = weights(a,c,e,ua)
    t = 1<<(26-a.bit_count()-c.bit_count())
    ub = int(w[has].sum()+np.maximum(w[s],w[F^s]).sum())
    key = (group,e.bit_count(),c.bit_count())
    if not always and records[key] and Fraction(ub,t)<=records[key][0][0]:
        return
    val,line,base,ac,pick = optimize(w)
    r = (Fraction(val,t),a,c,e,val,t,line,base,ub)
    if always:
        records[key].append(r)
    elif not records[key] or r[0]>records[key][0][0]:
        records[key][:] = [r]

# Exact group maxima for epsilon=0; process large A first to get incumbents.
ar = sorted((a for a in range(N) if a.bit_count()>=3 and a==canonical(a)),
            key=int.bit_count,reverse=True)
for a in ar:
    ua = unions(a)
    for c in cs:
        if (a,c)!=(F,1):
            test("unperturbed",a,c,0,ua)

# Optimize every full-A perturbed system, and every proper-A perturbed
# survivor of the half-target screen from turn 3.
for a in [F]+[F^(1<<i) for i in range(13)]:
    ua = unions(a)
    for e in es:
        for c in (cs if a==F else [1]):
            test("full A" if a==F else "|A|=12",a,c,e,ua,always=True)

for k,rr in sorted(records.items()):
    print(k,"best=(ratio,A,C,E,size,target,line,base,upper)",max(rr),
          "min ratio among retained",min(z[0] for z in rr),flush=True)

# Independent count in original coordinates for the leading perturbed system.
# An eligible S must have an unflipped witness, since a blocker has size >=4.
# Hence all even coordinates are present when A is full.
a,c,e = F,1,1
w = weights(a,c,e,unions(a))
val,line,base,ac,pick = optimize(w)
selected = set(map(int,J[has & (w>0)]))
for i,x in enumerate(six):
    y = x if pick>>i&1 else F^x
    if w[y]:
        selected.add(y)
assert all(x&y for x in selected for y in selected)
B = sum(1<<(2*i) for i in range(13)) | 2
def shift26(x,t):
    return ((x<<t)|(x>>(26-t))) & ((1<<26)-1)
T = [shift26(B,2*i+(e>>i&1)) for i in range(13)]
direct = Counter()
for u in range(N):
    S = (B^2) | sum(1<<(2*i+1) for i in range(13) if u>>i&1)
    p = sum(1<<i for i,t in enumerate(T) if S&t==t)
    if block[p]:
        direct[p] += 1
assert direct == Counter({int(x):int(w[x]) for x in J[block & (w>0)]})
assert sum(direct[x] for x in selected)==val
print("leading system: degree histogram on positive gains",
      Counter((ac&adj[i]).bit_count() for i in range(len(six)) if ac>>i&1),
      "selected sixes",pick.bit_count(),"direct family count",val)
print("leading system: (contains line,profile size,weight) -> # selected profiles",
      sorted(Counter((bool(has[x]),x.bit_count(),direct[x]) for x in selected).items()))
print("normalized systems", (len(ar)*7-1) + (8099+1)*len(es)*7,
      "labelled systems",8100*91*378-13)
```
