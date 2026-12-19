```python
from math import comb
from collections import Counter
from time import monotonic

# All 72 timed-out missing-triple cases from turn 7, without conditioning
# on K,U,V. Complement so the missing triple trace is full, then permute
# that triple to 7. The only possible rank populations are (0,109-m,m,0),
# m=4,5,6, and a failure needs >=32 distinct interior-only four-probes.
N, D, need = 511, 7, 32
R = int.bit_count
L = [a for a in range(512) if R(a)==4]
F = [a for a in range(512) if R(a)==5 and a&D!=D]
bit = {a:1<<i for i,a in enumerate(L)}
def footprint(test):
    return sum(bit[a] for a in L if test(a))
def sub(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1)&s
def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b
forced = footprint(lambda a:a&D==D)
shadow = [footprint(lambda a,b=b:a&b==a) for b in F]
triples = [t for t in range(512) if R(t)==3 and t!=D]
star = [footprint(lambda a,t=t:a&t==t) for t in triples]
inc = [[i for i,t in enumerate(triples) if a&t==t] for a in L]
groups = []
for s in L:
    if s&D==D:
        continue
    fs = []
    for t in sub(s):
        if R(t) in (1,2):
            f = footprint(lambda a,s=s,t=t:a&s==t)
            assert R(f)==10
            fs.append((f,t))
    groups.append((s,fs))
def clique(h,r):
    z = 0
    for i in range(r,0,-1):
        if not h:
            break
        a = i
        while comb(a+1,i)<=h:
            a += 1
        z += comb(a,i+1)
        h -= comb(a,i)
    return z

def run(m):
    h = 17+m
    # For |T|=3, a missing interior trace T on S=T+i requires all
    # surviving members containing T to also contain i. If precisely five
    # extensions of T are rank-four holes, at most one i works. If all
    # six are holes, a full witness for S must be a five-set containing T;
    # intersection of all such five-sets allows at most two choices of i.
    # D itself gives nothing. Excluding its six incidences improves the
    # global incidence bound. Six-hole stars are six-cliques of the
    # complements of the holes, so their number is bounded by KK.
    global_common = (4*h-6+4*(clique(h,5)-1))//5
    scale = 2520
    seen = set()
    counts = Counter()
    unresolved = []
    peak = [-1,-1]
    deadline = monotonic()+85

    def visit(H,active,root=False):
        if H in seen:
            return
        if len(seen)%64==0 and monotonic()>deadline:
            raise TimeoutError
        seen.add(H)
        k = h-R(H)
        # Each chosen five-set consumes its entire shadow. Two different
        # five-sets have at most one common shadow member.
        costs = sorted(R(f&~H) for f in shadow)
        if costs[m-1]>k or sum(costs[:m])-comb(m,2)>k:
            counts["minority impossible"] += 1
            return
        common = global_common
        rare0 = rareAll = 0
        residual = []
        branches = {}
        rarecharges = [0]*126
        for s,ms in active:
            ms = [(f,t) for f,t in ms if R(f&~H)<=k]
            if not ms:
                continue
            rareAll += 1
            residual.append((s,ms))
            if any(not(f&~H) for f,t in ms):
                rare0 += 1
            else:
                for f,t in ms:
                    g = f&~H
                    for a in indices(g):
                        rarecharges[a] += scale//R(g)
                    if root:
                        key = (R(s&D),R(t&D),R(t))
                        branches.setdefault(key,g)
                    else:
                        branches[g] = g
        if rareAll+common<need:
            counts["probe bound"] += 1
            peak[0] = max(peak[0],rareAll+common)
            return
        prices = []
        zsum = ind = 0
        for f in star:
            d = R(f&H)
            z = max(0,d-4)
            zsum += z
            ind += max(0,min(6,d+k)-4)
            prices.append(max([0]+[scale*(w-z)//(v-d)
                                   for v,w in ((5,1),(6,2)) if d<v<=d+k]))
        charges = [sum(prices[i] for i in js) if not H&bit[a] else 0
                   for a,js in zip(L,inc)]
        common = min(common,ind,zsum+sum(sorted(charges,reverse=True)[:k])//scale)
        joint = zsum+rare0+sum(sorted((u+v for u,v in zip(charges,rarecharges)),
                                     reverse=True)[:k])//scale
        ub = min(joint,common+rareAll,
                 common+rare0+sum(sorted(rarecharges,reverse=True)[:k])//scale)
        if ub<need:
            peak[0] = max(peak[0],ub)
            counts["charge bound"] += 1
            return
        if common+rare0>=need:
            # Not a certificate of a candidate: this is only an upper bound.
            counts["open relaxation"] += 1
            peak[1] = max(peak[1],ub)
            if not unresolved:
                unresolved.append(([a for a in L if bit[a]&H],k,rare0,common,ub))
            return
        # Any violation realizes one more distinct rare probe. All initial
        # branches sharing the root key are conjugate under S3 x S6.
        minimal = []
        for g in sorted(set(branches.values()),key=lambda z:(R(z),z)):
            if not any((g&f)==f for f in minimal):
                minimal.append(g)
                visit(H|g,residual)
    try:
        visit(forced,groups,True)
        status = "open" if unresolved else "closed"
    except TimeoutError:
        status = "timeout"
    print("minority rank-five size",m,"total holes",h,
          "global common UB",global_common,"nodes",len(seen),
          "terminal counts",dict(counts),"peak pruned/open bounds",peak,
          "status",status,"first open (hole masks,k,rare0,commonUB,jointUB)",
          unresolved[:1],flush=True)

for m in (4,5,6):
    run(m)
```
