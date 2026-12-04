```python
from math import comb
from functools import cache
from collections import defaultdict, Counter
from hashlib import sha256
from time import monotonic
import numpy as np

start = monotonic()
H = 14
lastq = [28,32,35,38,40,34,30,29,30,26,23,24,24,19,19,19,19,19]
params = [(p,q) for p,r in enumerate(lastq,2) for q in range(p,r+1)]
assert len(params) == 317
sl = [(a,j-a) for j in range(7) for a in range(j+1)]

@cache
def S(d,r):
    return sum(comb(d,j) for j in range(r+1))

@cache
def benchmark(p,q):
    # Include odd block sizes as an independent check of the split maximum.
    def I(m,t):
        r,free = divmod(m-t,2)
        return (1<<free)*S(t+2*r,r)
    n = p+q+H
    values = tuple(I(m,p)*I(n-m,q) for m in range(p,n-q+1))
    return max(values),values[::2]

U = np.array([[(u & ((1<<h)-1)).bit_count() for h in range(15)]
              for u in range(1<<14)], dtype=np.int16)
K = U[:,-1]
peak = (2*U-np.arange(15)).max(axis=1)
legal = [np.flatnonzero((peak>=2*a)&(peak>=2*K+2*b-14)).tolist() for a,b in sl]
raw = [(g,u) for g,us in enumerate(legal) for u in us]
assert len(raw)==62596

def bits(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

def oracle(vertices):
    gs, us = np.array(vertices,dtype=np.int32).T
    aa,bb = np.array(sl,dtype=np.int16)[gs].T
    V = U[us]
    L, R = [], []
    for h in range(15):
        left = V[:,h]-aa
        right = 14-h-V[:,-1]+V[:,h]-bb
        L.append([bits(left>=z) for z in range(21)])
        R.append([bits(right>=z) for z in range(21)])
    def row(g,u):
        # Both tests at the SAME prefix, using all fifteen prefixes.
        return_row = 0
        for h,x,y in queries[g,u]:
            return_row |= L[h][x] & R[h][y]
        return return_row
    return row

queries = {}
for g,u in raw:
    a,b = sl[g]
    pref = U[u].tolist()
    queries[g,u] = tuple((h,h-v+a,pref[-1]-v+b) for h,v in enumerate(pref))

# Verify every split-minus-pin lower witness on the full profile universe,
# including diagonal pairs. Aggregate exact cardinalities separately by slice.
oc = oracle(raw)
gs,us = np.array(raw).T
aa,bb = np.array(sl)[gs].T
split_masks = []
split_counts = []
for i in range(8):
    h = 2*i
    take = (h-U[us,h]+aa<=i) & (K[us]-U[us,h]+bb<=7-i)
    split_masks.append(bits(take))
    split_counts.append(np.bincount(gs[take],minlength=len(sl)).tolist())
for v,(g,u) in enumerate(raw):
    row = oc(g,u)
    bit = 1<<v
    assert row & bit
    for m in split_masks:
        if m & bit:
            assert not (m & ~row)
del oc
mon = {(p,q):[comb(p,a)*comb(q,b) for a,b in sl] for p,q in params}
lower = {}
for p,q in params:
    P,z = benchmark(p,q)
    sizes = [sum(x*y for x,y in zip(c,mon[p,q])) for c in split_counts]
    assert sizes == [s-comb(p,i)*comb(q,7-i) for i,s in enumerate(z)]
    lower[p,q] = max(sizes)
print("all eight pin-deleted splits checked on every occupied profile pair;"
      " all 317 cardinality vectors match the binomial formula",flush=True)

def quotient(vertices):
    orig = oracle(vertices)
    buckets = defaultdict(list)
    reps, mult, deg = [], [], []
    for j,key in enumerate(vertices):
        g,u = key
        row = orig(g,u)
        assert row & (1<<j)
        bucket = buckets[hash(row)]
        for t in bucket:
            if orig(*reps[t])==row:
                mult[t][g] = mult[t].get(g,0)+1
                break
        else:
            bucket.append(len(reps))
            reps.append(key); mult.append({g:1})
            deg.append(len(vertices)-row.bit_count())
    assert sum(sum(m.values()) for m in mult)==len(vertices)
    return reps,[tuple(m.items()) for m in mult],deg

def weights(mult,z):
    w = mon[z]
    return [sum(c*w[g] for g,c in m) for m in mult]

def ordered(reps,mult,deg,seed):
    w = weights(mult,seed)
    order = sorted(range(len(w)),key=lambda t:(deg[t],-w[t],reps[t]))
    rr = [reps[t] for t in order]
    oc = oracle(rr)
    full = (1<<len(rr))-1
    adj = [full ^ oc(*v) for v in rr]
    return full,adj,[mult[t] for t in order]

def cover(full,adj,rem):
    active = full
    cost = 0
    for i,neighbors in enumerate(adj):
        while rem[i]:
            rest = active & neighbors
            if not rest:
                cost += rem[i]
                rem[i] = 0
                active ^= 1<<i
                break
            c = [i]
            charge = rem[i]
            while rest:
                bit = rest & -rest
                j = bit.bit_length()-1
                c.append(j)
                if charge>rem[j]:
                    charge=rem[j]
                rest &= adj[j]
            assert charge>0
            cost += charge
            for j in c:
                rem[j] -= charge
                if not rem[j]:
                    active ^= 1<<j
    assert active==0 and not any(rem)
    return cost

groups = defaultdict(list)
for z in params:
    p,q=z
    groups[min(p,6),min(q,6)].append(z)
ub = {}
for (a,b),zz in sorted(groups.items()):
    vertices = [(g,u) for g,u in raw if sl[g][0]<=a and sl[g][1]<=b]
    reps,mult,deg = quotient(vertices)
    seed=zz[len(zz)//2]
    full,adj,mm = ordered(reps,mult,deg,seed)
    for z in zz:
        ub[z] = cover(full,adj,weights(mm,z))
        assert ub[z]>=lower[z]
    del adj
    print("support", (a,b), "direct covers",len(zz),"exact",
          sum(ub[z]==lower[z] for z in zz),
          "elapsed",round(monotonic()-start,1),flush=True)

print("direct total",len(ub),"at most product",sum(ub[z]<=benchmark(*z)[0] for z in ub),
      "exact maxima",sum(ub[z]==lower[z] for z in ub))
print("nonmatching covers (pair,lower,P,upper)",
      [(z,lower[z],benchmark(*z)[0],ub[z]) for z in params if ub[z]!=lower[z]][:50])
print("exact ties",[(z,ub[z]) for z in params if ub[z]==lower[z]==benchmark(*z)[0]])
print("exact positive deficits <=10",
      [(z,ub[z],benchmark(*z)[0]) for z in params
       if ub[z]==lower[z] and 0<benchmark(*z)[0]-ub[z]<=10])
table = "".join(f"{p},{q},{lower[p,q]},{benchmark(p,q)[0]},{ub[p,q]}\n" for p,q in params)
print("SHA256 of lexicographic p,q,lower,P,upper rows:",sha256(table.encode()).hexdigest())

# Independently enumerate the closest strict near-miss at (n,p,q)=(21,3,4).
p,q,i=3,4,3
n=p+q+14
X=(1<<(p+2*i))-1
Y=((1<<n)-1)^X
first=(1<<p)-1
last=((1<<q)-1)<<(n-q)
count=0
removed=[]
for f in range(1<<n):
    if (X & ~f).bit_count()<=i and (Y & f).bit_count()<=7-i:
        if (first & ~f).bit_count()+(last & f).bit_count()==7:
            removed.append([j+1 for j in range(n) if (f>>j)&1])
        else:
            count+=1
assert count==lower[p,q]==103219 and len(removed)==1
print("explicit near-miss: X=[9], at most 3 omissions on X and 4 inclusions off X;",
      "deleted sets",removed,"size",count,"all-splits P",benchmark(p,q)[0])
```
