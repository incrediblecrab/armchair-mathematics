```python
import itertools as it
import hashlib
from collections import Counter, defaultdict
from functools import lru_cache

# Compress a possible tight witness U x T by its high masks and low counts.
# Low labels 0,1 are special (the two fixed low-low edges); the other six
# labels can be permuted independently on each shore.
H = [0]*10
squares = []
def bitset(js):
    return sum(1 << j for j in js)
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b
for o in (0,5):
    sq = [(o+i,o+j) for i in (0,1) for j in (0,1)]
    squares.append(sq)
    for i,j in sq+[(o+i,o+j) for i,j in
                   ((0,2),(2,2),(2,3),(3,0),(3,4),(4,4))]:
        H[i] |= 1<<j
K = [bitset(i for i in range(10) if H[i]>>j&1) for j in range(10)]
HH = [(i,j) for i in range(10) for j in bits(H[i])]
def table(h):
    N = [0]*1024
    dup = [0]*1024
    for m in range(1,1024):
        b = m&-m
        r = h[b.bit_length()-1]
        N[m] = N[m-b]|r
        dup[m] = dup[m-b]|(N[m-b]&r)
    # Minimum fixed high-neighbor surplus among nonempty subsets.
    sur = [20]+[N[m].bit_count()-m.bit_count() for m in range(1,1024)]
    for i in range(10):
        for m in range(1024):
            if m>>i&1:
                sur[m] = min(sur[m],sur[m^(1<<i)])
    return N,dup,sur
N,dup,sur = table(H)
Q,_,tsur = table(K)

@lru_cache(None)
def flowable(inside,outside,sp,reg):
    # All cross-pair fills are simple and have exact margins. For any
    # subset of high rows, the usable capacity at a low column is its
    # demand capped by the number of eligible rows in the subset.
    # Among subsets of a given pair of sizes, test the greatest demand.
    for i in range(len(inside)+1):
        for j in range(len(outside)+1):
            cap = (sp*min(3,j)+(2-sp)*min(3,i+j)
                   +reg*min(4,j)+(6-reg)*min(4,i+j))
            if sum(inside[:i])+sum(outside[:j]) > cap:
                return False
    return True

def shore(h,sur):
    allowed = []
    for m in range(1024):
        inside = tuple(sorted((5-h[i].bit_count() for i in bits(m)),reverse=True))
        outside = tuple(sorted((5-h[i].bit_count() for i in bits(1023^m)),reverse=True))
        d = defaultdict(list)
        for sp,reg in it.product(range(3),range(7)):
            if not flowable(inside,outside,sp,reg):
                continue
            # A pure high subset of m has at most 8-sp-reg low neighbors.
            if m and sur[m]+8-sp-reg < 3:
                continue
            # A pure low subset of the chosen lows has only 10-|m|
            # possible high neighbors, plus the distinct low-low mates.
            if sp+reg and 10-m.bit_count()-reg < 3:
                continue
            d[sp+reg].append(sp)
        allowed.append(d)
    return allowed
LA = shore(H,sur)
RA = shore(K,tsur)
cat = defaultdict(list)
counts = Counter()
for s in range(1,1024):
    # Exactly one fixed high-high edge crosses the high rectangle.
    for j in bits(N[s] & ~dup[s]):
        i, = bits(K[j]&s)
        avail = 1023^N[s]
        sub = avail
        while True:
            t = sub | (1<<j)
            counts["high rectangles"] += 1
            rest = 16-s.bit_count()-t.bit_count()
            for b,spbs in LA[s].items():   # b lows on right, a lows on left
                a = rest-b
                for spa in RA[t].get(a,()):
                    for spb in spbs:
                        if spa+spb<=2:
                            cat[i,j].append((s,t,a,b,spa,spb))
            if not sub:
                break
            sub = (sub-1)&avail
print("fixed one-crossing high rectangles",counts["high rectangles"])
print("flow/expansion-compatible rectangle orbits per edge (first component)",
      [(e,len(cat[e])) for e in HH if e[0]<5],flush=True)

# For each prescribed pair of square contractions, the remaining eight
# high vertices on each shore must match the eight opposite lows.
# At a shared head the left sets of the heavy witnesses are disjoint;
# at a shared tail their right sets are disjoint (paper, Lemma 2.1).
# Test existence of distinct low labels locally, even for triples.
def compatible(group,row):
    im,ic,ip = (1,3,5) if row else (0,2,4)
    seen = sp = reg = 0
    for w in group:
        if seen & w[im]:
            return False
        seen |= w[im]
        sp += w[ip]
        reg += w[ic]-w[ip]
    return sp<=2 and reg<=6

digest = hashlib.sha256()
for pair in it.product(*squares):
    left = bitset(i for i,j in pair)
    right = bitset(j for i,j in pair)
    dom = {e:[w for w in cat[e] if w[2]+(w[1]&~right).bit_count()<=8
              and w[3]+(w[0]&~left).bit_count()<=8] for e in HH if e not in pair}
    initial = [len(dom[e]) for e in dom]
    rounds = []
    if min(initial,default=0):
        while True:
            keep = {e:set(dom[e]) for e in dom}
            for row in (True,False):
                coord = 0 if row else 1
                im,ic,ip = (1,3,5) if row else (0,2,4)
                for v in range(10):
                    es = [e for e in dom if e[coord]==v]
                    if len(es)<2:
                        continue
                    ds = [{(w[im],w[ip],w[ic]-w[ip]) for w in dom[e]} for e in es]
                    supported = [set() for e in es]
                    # Two or three disjoint masks, with independent capacities
                    # of two special labels and six ordinary labels.
                    def visit(prefix,seen,sp,reg):
                        k = len(prefix)
                        if k==len(ds):
                            for p,z in enumerate(prefix):
                                supported[p].add(z)
                            return
                        for z in ds[k]:
                            m,x,y = z
                            if not (seen&m) and sp+x<=2 and reg+y<=6:
                                visit(prefix+(z,),seen|m,sp+x,reg+y)
                    visit((),0,0,0)
                    for e,good in zip(es,supported):
                        keep[e].intersection_update(w for w in dom[e] if
                            (w[im],w[ip],w[ic]-w[ip]) in good)
            nxt = {e:sorted(v) for e,v in keep.items()}
            lens = [len(v) for v in nxt.values()]
            rounds.append((min(lens),sum(lens)))
            if min(lens)==0 or sum(lens)==sum(len(v) for v in dom.values()):
                dom=nxt
                break
            dom=nxt
    zeros = [e for e in dom if not dom[e]]
    print("square pair",pair,"initial min/total",min(initial),sum(initial),
          "rounds",rounds,"impossible edges",zeros,flush=True)
    digest.update(repr((pair,[(e,sorted(dom[e])) for e in dom])).encode())
print("domain audit",digest.hexdigest())
```
