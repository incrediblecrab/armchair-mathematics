```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic

# q=1: the core and the matching edge together form a clique D of size s+2.
# In the complement, H occurs in the host iff deleting three vertices leaves
# a subgraph of P4 plus isolates (the complement of P4 is P4).
# Process all 1024 internal complement graphs on X simultaneously.
start = monotonic()
Xedges = list(combinations(range(5), 2))
ALL = (1 << 1024) - 1
present = [sum(1 << g for g in range(1024) if g >> i & 1) for i in range(10)]
B = [sum(1 << g for g in range(1024) if 10-g.bit_count() == b) for b in range(11)]
nonunivX = [sum(1 << g for g in range(1024)
                 if any(x in e and g >> i & 1 for i,e in enumerate(Xedges)))
            for x in range(5)]
goodbudget = [sum(B[:max(0,min(11,h-6))]) for h in range(32)]  # b <= h-7
Ts = sorted((t for t in range(1,32) if t.bit_count() >= 2), key=int.bit_count)
inside = {t: [i for i,(u,v) in enumerate(Xedges) if (t >> u) & (t >> v) & 1] for t in Ts}

def subpath(edges):
    if len(edges)>3:
        return False
    deg = Counter(v for e in edges for v in e)
    return len(deg)<=4 and max(deg.values(),default=0)<=2 and not (len(edges)==3 and len(deg)==3)

patterns = {}
for t in Ts:
    patterns[t] = []
    ix = inside[t]
    for k in range(min(3,len(ix))+1):
        for chosen in combinations(ix,k):
            es = [Xedges[i] for i in chosen]
            if not subpath(es):
                continue
            w = ALL
            for i in ix:
                w &= present[i] if i in chosen else ~present[i]
            patterns[t].append((es,w))

@lru_cache(None)
def small(t, cols):
    cross = [(x,5+j) for j,m in enumerate(cols) for x in range(5) if m>>x&1]
    if not subpath(cross):
        return 0
    w = 0
    for es,bits in patterns[t]:
        if subpath(cross+es):
            w |= bits
    return w

@lru_cache(maxsize=180000)
def for_T(t, active):
    # T survives in X; spend the remaining |T|-2 deletions on active columns.
    keep = max(0,len(active) - (t.bit_count()-2))
    if keep>2:
        return 0  # three nonisolated independent D vertices cannot fit in P4
    if not keep:
        return small(t,())
    return union(small(t,k) for k in set(combinations(active,keep)))

def union(gen):
    w=0
    for g in gen:
        w |= g
    return w

@lru_cache(maxsize=110000)
def contains(cols):
    w=0
    for t in Ts:
        r=t.bit_count()-2
        act = [v&t for v in cols if v&t]
        if len(act)>r+2:
            continue
        w |= for_T(t,tuple(sorted(act)))
        if w==ALL:
            break
    return w

def complete_check(cols):
    h = sum(m.bit_count() for m in cols)
    poss = goodbudget[h]
    # At s=4 all universals must be discarded. D has none by construction.
    for x in range(5):
        if not any(m>>x&1 for m in cols):
            poss &= nonunivX[x]
    if not poss:
        return (0,0,0,0)
    before = contains(cols)
    poss &= ~before
    pre = poss.bit_count()
    # If X has a complement edge i, moving from host G to G+e clears bit i.
    for i in range(10):
        poss &= ~present[i] | (before << (1<<i))
    mid = poss.bit_count()
    for j,m in enumerate(cols):
        if not poss:
            break
        if j and cols[j-1]==m:
            continue
        for x in range(5):
            if m>>x&1:
                new = tuple(sorted(cols[:j]+cols[j+1:]+(m^(1<<x),)))
                poss &= contains(new)
                if not poss:
                    break
    return pre,mid,poss.bit_count(),poss

# Exact orbit enumeration for multisets of nonzero D-column masks, under S5.
perms = [tuple(sum(1<<p[x] for x in range(5) if m>>x&1) for m in range(32))
         for p in permutations(range(5))]
def next_level(prev):
    pending = {tuple(sorted(c+(v,))) for c in prev for v in range(1,32)}
    reps=[]
    while pending:
        c=pending.pop()
        reps.append(c)
        pending.difference_update(tuple(sorted(p[v] for v in c)) for p in perms)
    return sorted(reps)

# Sanity check the whole 1024-bit containment decision against direct deletion
# on incidence patterns including empty columns.
def direct(cols,g):
    ee=[e for i,e in enumerate(Xedges) if g>>i&1]
    ee += [(x,5+j) for j,m in enumerate(cols) for x in range(5) if m>>x&1]
    return any(subpath([e for e in ee if not set(e).intersection(D)])
               for D in combinations(range(5+len(cols)),3))
for c in [(0,)*6,(1,1,2,2,4,8),(3,3,5,7,9,16),(2,6,9,14,19,29)]:
    w=contains(c)
    for g in (0,1,7,31,53,117,302,683,1023):
        assert direct(c,g)==bool(w>>g&1)

lev=[()]
for t in range(1,7):
    lev=next_level(lev)
    print("column count, incidence orbits:",t,len(lev),flush=True)

counts=[0,0,0]
done=0
for cols in lev:
    a,b,c,w=complete_check(cols)
    for i,v in enumerate((a,b,c)):
        counts[i]+=v
    done+=1
    while w:
        bb=w&-w
        g=bb.bit_length()-1
        w-=bb
        # Apply split filter only to fully critical survivors; it cannot conceal a hit.
        n=11
        es=[e for i,e in enumerate(Xedges) if g>>i&1]+[
            (x,5+j) for j,m in enumerate(cols) for x in range(5) if m>>x&1]
        hostdeg=sorted((n-1-sum(v in e for e in es) for v in range(n)),reverse=True)
        k=max(i+1 for i,d in enumerate(hostdeg) if d>=i)
        if sum(hostdeg[:k])==k*(k-1)+sum(hostdeg[k:]):
            print("split survivor",cols,g,flush=True)
            continue
        assert not direct(cols,g)
        assert all(direct(cols,g^(1<<i)) for i in range(10) if g>>i&1)
        for j,m in enumerate(cols):
            for x in range(5):
                if m>>x&1:
                    assert direct(cols[:j]+(m^(1<<x),)+cols[j+1:],g)
        print("COUNTEREXAMPLE s=4 q=1 n=11; all complement edges:",es,
              "edge count",55-len(es),"RHS",39,flush=True)
        raise SystemExit
    if done%4096==0 and monotonic()-start>265:
        break
print("q=1 s=4 arbitrary masks; completed incidence orbits",done,"of",len(lev),
      "positive-gap H-free, then all X-X critical, then all D-X critical:",counts,flush=True)
```
