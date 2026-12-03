```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product

# Enumerate necessary Tutte partitions for one of SIX present ordinary
# edges, without assuming any slack sets, D=B, or a particular H[B].
V = range(24)
B = tuple(range(5,12))
E = set(combinations(V,2))
base = {(i,j) for i in range(5) for j in B if (i,j) != (4,5)}
keep = set(combinations(range(4),2)) | {(4,5)}
edge = (0,1)
full = (1<<24)-1

def mask(xs):
    return sum(1 << x for x in xs)
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def adj(es):
    h = [0]*24
    for i,j in es:
        h[i] |= 1<<j
        h[j] |= 1<<i
    return h
def pm(a):
    @cache
    def p(s):
        if not s:
            return True
        i = (s & -s).bit_length()-1
        t = s ^ (1<<i)
        return any(p(t ^ (1<<j)) for j in bits(t & a[i]))
    return p

def cut13(h, fixed):
    # F,C disjoint, H complete across, F odd, |F|+|C|=13.
    # A guaranteed near-perfect matching on F and perfect matching on C
    # force a 5-matching on the remaining 11 vertices Y. If some c in C
    # is guaranteed G-complete to Y, this matches Y+c whereas F+(C-c)
    # cannot match. A degree cap of 9 allows only |F| in {5,7,9}.
    f = pm(fixed)
    seen = set()
    for n in h:
        for k in (5,7,9):
            for fs in combinations(bits(n), k):
                F = mask(fs)
                if F in seen:
                    continue
                seen.add(F)
                cn = full
                for i in fs:
                    cn &= h[i]
                if cn.bit_count() < 13-k or not any(f(F ^ (1<<i)) for i in fs):
                    continue
                for cs in combinations(bits(cn),13-k):
                    C = mask(cs)
                    Y = full ^ (F|C)
                    if any(not (Y & ~fixed[i]) for i in cs) and f(C):
                        return True
    return False

@cache
def parts(n,k,lo=1):
    if not k:
        return [()] if n == 0 else []
    return [(v,)+r for v in range(lo,n+1,2) for r in parts(n-v,k-1,v)]
@cache
def splits(caps,budget=4):
    if not caps:
        return [()]
    return [(v,)+r for v in range(min(caps[0],budget)+1)
            for r in splits(caps[1:],budget-v)]

tot = Counter()
shapes = defaultdict(Counter)
survivors = []
for t in range(6):
    for a in range(1,13-t,2):
        for b in range(a,13-t-a+1,2):
            for z in parts(12-t-a-b,t):
                sizes = (a,b)+z
                free = (a-1,b-1)+z
                for extra in splits(free):
                    # An extra in a neutral group occupies one slack slot
                    # at EACH endpoint. The only possible extras are x and
                    # the 12 outsiders: rows 2 and 3 see both endpoints.
                    neutral = sum(extra[2:])
                    if max(extra[:2])+neutral > 2:
                        continue
                    cols = tuple(n-m for n,m in zip(free,extra))
                    if sum(cols)>7:
                        continue
                    for y in range(-1,len(sizes)):
                        if (y<0 and sum(cols)==7) or (y>=0 and not cols[y]):
                            continue
                        for x in range(-1,len(sizes)):
                            if x>=0 and not extra[x]:
                                continue
                            # Canonicalize endpoint interchange and neutral
                            # group permutations, including the x,y marks.
                            sig = tuple(zip(sizes,extra,
                                            (int(i==x) for i in range(len(sizes))),
                                            (int(i==y) for i in range(len(sizes)))))
                            if sig[0]>sig[1] or tuple(sorted(sig[2:]))!=sig[2:]:
                                continue
                            groups = [[0],[1]]+[[] for _ in z]
                            ib,iw = 6,12
                            for i,gp in enumerate(groups):
                                if i==y:
                                    gp.append(5)
                                if i==x:
                                    gp.append(4)
                                nc,nw = cols[i]-int(i==y),extra[i]-int(i==x)
                                gp.extend(range(ib,ib+nc))
                                gp.extend(range(iw,iw+nw))
                                ib += nc
                                iw += nw
                            H = base.copy()
                            for g1,g2 in combinations(groups,2):
                                H.update(tuple(sorted((i,j))) for i,j in product(g1,g2)
                                         if {i,j}!={0,1})
                            tot["canonical partitions"] += 1
                            h = adj(H)
                            if keep&H or max(s.bit_count() for s in h)>9:
                                continue
                            tot["degree legal"] += 1
                            g = [full ^ (1<<i) ^ n for i,n in enumerate(h)]
                            p = pm(g)
                            if not p(4095):
                                continue
                            tot["root matches"] += 1
                            nonbar = mask(i for grp in groups for i in grp)
                            pools = [[i for i in vs if not (nonbar>>i&1)]
                                     for vs in ((2,3),(4,),(5,),B[1:],range(12,24))]
                            def bars(j,left,s):
                                if not left:
                                    yield s
                                elif j<len(pools):
                                    for k in range(min(left,len(pools[j]))+1):
                                        yield from bars(j+1,left-k,s | mask(pools[j][:k]))
                            eligible = [s for s in bars(0,t,nonbar) if p(s) and p(full^s)]
                            if not eligible:
                                continue
                            tot["positive template"] += 1
                            tot["positive half types"] += len(eligible)
                            sat = {i for i,n in enumerate(h) if n.bit_count()==9}
                            fixed = adj(keep | {ij for ij in E-H if set(ij)&sat})
                            ruled = cut13(h,fixed)
                            shapes[t,sizes,extra]["cut" if ruled else "open"] += 1
                            if not ruled:
                                survivors.append((t,sizes,extra,x,y))
                            p.cache_clear()
print("One edge of ordinary K4, unrestricted slacks and B-core:", sorted(tot.items()))
for k,d in sorted(shapes.items()):
    print("(barrier,group sizes,extras by group)", k, dict(d))
print("Unexcluded distinguished placements grouped as (x group,y group); -1=absent")
places = defaultdict(list)
for t,sizes,extra,x,y in survivors:
    places[t,sizes,extra].append((x,y))
for k,vs in sorted(places.items()):
    print(k, sorted(vs))
```
