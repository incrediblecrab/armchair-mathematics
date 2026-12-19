```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
import networkx as nx

# Remove the previous limits of two exceptional bags and five vertices per
# bag. Test every reduced interval/pair quotient on <=7 bags, every s>=4,
# and arbitrary finite linear forests in ALL bags. First minimize the edge
# surplus exactly subject to the necessary common-s-clique tests.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def label_kind(B):
    h = len(B)
    full = (1 << h)-1
    F = [full ^ (1 << i) ^ B[i] for i in range(h)]
    cl = [m for m in range(1,full+1)
          if all(not (m & ~(F[i] | 1 << i)) for i in bits(m))]
    maximal = [m for m in cl if all(m & ~F[i] for i in bits(full ^ m))]
    @lru_cache(None)
    def interval(rem,seen):
        if not rem:
            return True
        future = 0
        for j in bits(rem):
            future |= maximal[j]
        active = seen & future
        return any(not (active & ~maximal[j]) and
                   interval(rem ^ (1 << j),seen | maximal[j]) for j in bits(rem))
    I = interval((1 << len(maximal))-1,0)

    pairs = list(combinations(range(h),2))
    blocks = [(m,sum(1 << j for j,(a,b) in enumerate(pairs)
                     if m >> a & 1 and m >> b & 1)) for m in cl if m.bit_count()>1]
    rem = 0
    for m,p in blocks:
        rem |= p
    @lru_cache(None)
    def pair(r,one,two):
        if not r:
            return True
        b = r & -r
        return any(p & b and not p & ~r and not m & two and
                   pair(r ^ p,one | m,two | (one & m)) for m,p in blocks)
    return I,pair(rem,0,0)

# Bag types: singleton, independent >=2, single edge, exact P3, and
# any other linear forest with an edge. In the last class some internal
# nonedge has NO common internal neighbor; minimum realization is K2+K1.
# Columns: minimum order, minimum size, flexible, has a universal vertex
# in its minimum realization. All enlargements are possible via isolates.
data = ((1,0,False,True), (2,0,True,False), (2,1,False,True),
        (3,2,False,True), (3,1,True,False))
def rhs(s,m):
    return s*(s-1)//2+s*m+m//2+2*(m%2)

def run():
    quot = Counter()
    rows = defaultdict(Counter)
    closest = {}
    strict_examples = []
    for Q in nx.graph_atlas_g():
        h = len(Q)
        if not h or not nx.is_connected(Q):
            continue
        B = tuple(sum(1 << j for j in Q[i]) for i in range(h))
        kind = label_kind(B)
        if not any(kind):
            continue
        quot[h,kind] += 1
        joins = tuple(sorted(tuple(sorted(e)) for e in Q.edges()))
        full = (1 << h)-1
        U = {i for i in range(h) if (B[i] | 1 << i)==full}
        gaps = {B[i]&B[j] for i,j in combinations(range(h),2) if not B[i] >> j & 1}
        for mask in range(1 << h):
            w = [1+((mask >> i)&1) for i in range(h)]
            om = [0]*(1 << h)
            for m in range(1,1 << h):
                b = m & -m
                i = b.bit_length()-1
                om[m] = max(om[m^b],w[i]+om[m&B[i]])
            top = om[-1]
            # H-free implies top<=s+3. Every new target uses the added
            # edge in a K_{s+2}, hence top>=s+1, and its original common
            # neighborhood contains a K_s.
            upper = min([top-1]+[om[m] for m in gaps])
            for s in range(max(4,top-3),upper+1):
                opts = []
                for i in range(h):
                    ext = om[B[i]]
                    choices = ([0]+([1] if ext>=s else []) if w[i]==1 else
                               [2]+([3] if ext+1>=s else [])+([4] if ext>=s else []))
                    # Peeling a universal vertex also peels one center;
                    # stop at s=3, where equality is given in the paper.
                    opts.append([t for t in choices if i not in U or not data[t][3]])
                for types in product(*opts):
                    size = [data[t][0] for t in types]
                    flex = [i for i,t in enumerate(types) if data[t][2]]
                    E0 = sum(data[t][1] for t in types)+sum(size[i]*size[j] for i,j in joins)
                    n0 = sum(size)
                    t0 = max(0,s+4-n0)
                    if flex:
                        ext_sizes = {i:sum(size[j] for j in bits(B[i])) for i in flex}
                        d = min(ext_sizes.values())
                        # If a flexible bag had just s external vertices,
                        # they would form a clique, and every nonneighbor
                        # bag would have to see all s. They would be universal.
                        assert d>=s+1
                        dest = next(i for i in flex if ext_sizes[i]==d)
                        # For t extra vertices, E_min is EXACTLY E0+d*t:
                        # extra cross-products are nonnegative, and putting
                        # all t isolates in dest attains it. At fixed parity
                        # surplus grows by 2*d-(2*s+1)>=1 every two vertices.
                        ts = (t0,t0+1)
                    elif t0:
                        continue
                    else:
                        d,dest,ts = 0,-1,(0,)
                    val,t = min((E0+d*t-rhs(s,n0+t-s),t) for t in ts)
                    row = rows[h]
                    row["profiles"] += 1
                    row["strict minima"] += int(val<0)
                    row["equality minima"] += int(val==0)
                    if flex:
                        row["unbounded profiles"] += 1
                    rec = (val,n0+t,s,E0+d*t,kind,joins,types,dest,t)
                    if h not in closest or rec<closest[h]:
                        closest[h] = rec
                    if val<0 and len(strict_examples)<6:
                        strict_examples.append(rec)
    print("recognized quotients by (order,(interval,pair)):",sorted(quot.items()))
    print("profiles count assignments on fixed atlas representatives, not isomorphism classes")
    for h in sorted(rows):
        print("order",h,dict(rows[h]),"least attained relaxed surplus",closest[h][0])
    if closest:
        print("closest relaxed host (surplus,n,s,E,kind,joins,types,enlarged_bag,added_isolates):",
              min(closest.values()))
    print("first strict relaxed hosts:",strict_examples)
run()
```
