```python
import itertools
from collections import Counter
import numpy as np

def mask(xs):
    return sum(1 << x for x in xs)

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def subsets(xs, k):
    return [mask(s) for s in itertools.combinations(xs, k)]

def transpose(a):
    t = [0] * len(a)
    for i, row in enumerate(a):
        for j in bits(row):
            t[j] |= 1 << i
    return t

# Target the equality case of the copy-count filter. Use balanced bags
# (7,8) or (8,8), each internally 4-in/4-out regular, and four independent
# links in each direction. Initially there are exactly 16 high copies.
# Any safe greedy deletion in a 4-strong host first demotes BOTH endpoints,
# so a passing seed of this family must already be minimal.
#
# For an internal arc from an outgoing port to an incoming port, the
# opposite bag supplies an external detour disjoint from all internal ones.
# That bag is strong: a non-strong 4-regular bag would need two disjoint
# components of size >=5 (balance rules out inter-SCC arcs).
# Thus a critical internal port-port arc has at most TWO internally
# disjoint internal replacements. Enumerate exactly those weak arcs.
#
# A cut of size <=2 in bag-e separating its endpoints cannot have a
# singleton side (the endpoint has three other neighbors). A side of
# size two is also impossible: its nonendpoint has degree four but
# only one bagmate and two separator vertices. Both sides need >=3.
def shapes(b):
    return [(x,s,b-x-s) for s in range(3) for x in range(3,b-s)
            if b-x-s >= 3]

print("possible local weak-arc cut sizes (X,S,Y) at 7,8:",
      {b: shapes(b) for b in (7,8)}, flush=True)

# Order 7 cannot avoid internal port-port arcs: an outgoing port has
# four distinct internal heads but there are only THREE nonincoming ports.
# For order 8 all local weak arcs have a 3,2,3 witness. Normalize one:
# X=012, S=67, Y=345, distinguished edge 0->3.
n = 8
full = 255
X = mask([0,1,2])
S = mask([6,7])
Y = mask([3,4,5])

def anchored_bags():
    a = [0]*8
    for omit_out in (1,2,6,7):
        a[0] = ((X|S) ^ 1 ^ (1<<omit_out)) | (1<<3)
        for i in (1,2):
            a[i] = (X|S) ^ (1<<i)
        for omit_in in (4,5,6,7):
            choices = {}
            for i in (3,4,5,6,7):
                # Columns 4 and 5 must receive every permissible arc
                # from Y union S. Column 3 receives all but one, plus 0->3.
                mandatory = mask(j for j in (4,5) if j != i)
                if i not in (3,omit_in):
                    mandatory |= 1<<3
                free = [j for j in (0,1,2,6,7) if j != i]
                choices[i] = [mandatory|z for z in subsets(free,4-mandatory.bit_count())]
            order = sorted(choices, key=lambda i: len(choices[i]))
            cap = [4 - sum((a[i]>>j)&1 for i in (0,1,2)) for j in range(8)]
            def fill(h):
                if h == len(order):
                    assert not any(cap)
                    yield tuple(a)
                    return
                i = order[h]
                must = mask(j for j,c in enumerate(cap) if c == len(order)-h)
                used = mask(j for j,c in enumerate(cap) if c == 0)
                for row in choices[i]:
                    if row & used or (row & must) != must:
                        continue
                    a[i] = row
                    for j in bits(row):
                        cap[j] -= 1
                    yield from fill(h+1)
                    for j in bits(row):
                        cap[j] += 1
            yield from fill(0)

triples = list(itertools.combinations(range(8),3))
def weak_arcs(a):
    w = [0]*8
    for i,j,k in triples:
        A,B,C = a[i],a[j],a[k]
        outside = full ^ ((1<<i)|(1<<j)|(1<<k))
        # Y needs two columns unseen by X and a third hit exactly once.
        if (outside & ~(A|B|C)).bit_count() < 2:
            continue
        singles = outside & (A|B|C) & ~((A&B)|(B&C)|(C&A))
        w[i] |= singles & A
        w[j] |= singles & B
        w[k] |= singles & C
    return w

def local_census():
    scans = good_bags = good_quadruples = 0
    whist, caphist = Counter(), Counter()
    examples = []
    portsets = [1|b for b in subsets(range(1,8),3)]
    for a in anchored_bags():
        scans += 1
        w = weak_arcs(a)
        assert w[0] & (1<<3)
        whist[sum(v.bit_count() for v in w)] += 1
        bad = [r & ~z for r,z in zip(a,w)]
        best = -1
        found = False
        for P in portsets:
            forbidden = 0
            for i in bits(P):
                forbidden |= bad[i]
            Qallowed = full & ~forbidden
            if not (Qallowed & (1<<3)):
                continue
            best = max(best,Qallowed.bit_count())
            for q in itertools.combinations(bits(Qallowed ^ (1<<3)),3):
                Q = mask(q)|(1<<3)
                found = True
                good_quadruples += 1
                if len(examples) < 6:
                    examples.append((a,P,Q,w))
        caphist[best] += 1
        good_bags += found
    print("anchored labeled regular bags",scans,
          "weak-edge histogram",sorted(whist.items()),
          "maximum compatible incoming columns retaining head 3 (-1=none)",
          sorted(caphist.items()),"bags with compatible four ports each way",good_bags,
          "marked assignments",good_quadruples,"examples",examples,flush=True)

local_census()

# If there is NO internal port-port arc, every outgoing port must hit all
# four nonincoming ports, so looplessness gives P=Q. Regularity forces
# the whole bag to be bidirected K4,4. For two such bags, relabel the first
# link permutation to identity. Relabeling ports simultaneously on both
# sides conjugates the return permutation: five cycle types cover all 576
# pairs of permutations. Run the exact matching test on every type.
def clean_host(p):
    a = [0]*16
    for off in (0,8):
        for i in range(4):
            a[off+i] = 15 << (off+4)
            a[off+4+i] = 15 << off
    for i,j in enumerate(p):
        a[i] |= 1<<(8+i)
        a[8+i] |= 1<<j
    return a

pop = np.array([i.bit_count() for i in range(65536)],dtype=np.int16)
def repair(a):
    n = len(a)
    G = [r|(1<<i) for i,r in enumerate(a)]
    t = transpose(a)
    N = np.zeros(1<<n,dtype=np.uint32)
    for i,r in enumerate(G):
        b = 1<<i
        N[b:2*b] = N[:b]|r
    diff = pop[N]-pop-4
    valid = (pop>0)&(pop<=n-4)
    assert np.all(diff[valid]>=0)
    tight = np.flatnonzero(valid & (diff==0))
    R = mask(i for i in range(n) if not np.any(
        ((tight & (1<<i)) != 0) & ((tight & t[i]) == 0)))
    L = mask(j for j in range(n) if t[j].bit_count()==4)
    adj = [0 if R&(1<<i) else r&~R&(~L if a[i].bit_count()==4 else -1)
           for i,r in enumerate(G)]
    own = [-1]*n
    def aug(i,seen):
        for j in bits(adj[i]):
            if j in seen:
                continue
            seen.add(j)
            if own[j]<0 or aug(own[j],seen):
                own[j] = i
                return True
        return False
    m = sum(aug(i,set()) for i in range(n))
    return list(bits(R)),m,n-R.bit_count()-m,adj

def reach(a,u,live):
    seen = x = 1<<u
    while x:
        nb = 0
        for i in bits(x):
            nb |= a[i]
        x = nb & live & ~seen
        seen |= x
    return seen

def certify(a):
    t = transpose(a)
    ss = [s for h in range(4) for s in subsets(range(16),h)]
    for s in ss:
        live = 65535^s
        u = next(bits(live))
        assert reach(a,u,live) == reach(t,u,live) == live
    count = 0
    for i,row in enumerate(a):
        for j in bits(row):
            a[i] ^= 1<<j
            if row.bit_count()==4:
                s = a[i]
            elif t[j].bit_count()==4:
                s = t[j] ^ (1<<i)
            else:
                s = (15 << (8 if i>=8 else 0)) ^ (1<<i)
            assert s.bit_count()==3 and not s&((1<<i)|(1<<j))
            assert not reach(a,i,65535^s)&(1<<j)
            count += 1
            a[i] = row
    return len(ss),count

for p in [(0,1,2,3),(1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0)]:
    a = clean_host(p)
    R,m,d,adj = repair(a)
    print("return permutation",p,"forced",R,"residual edges",sum(r.bit_count() for r in adj),
          "matching",m,"deficiency",d,"vertex checks / critical arcs",certify(a),flush=True)
```
