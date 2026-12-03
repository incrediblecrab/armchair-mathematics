```python
from collections import Counter
from functools import cache
from itertools import combinations, product

# Test every multiplicity partition of four ordinary K4 rows whose
# two-element slack sets are equal or disjoint. The exceptional row x
# can itself belong to a slack pair. No H[B] or outsider edges are fixed
# unless demanded by the partition or a Tutte certificate.
V = range(24)
B = tuple(range(5, 12))
BM = sum(1 << i for i in B)
full = (1 << 24) - 1
E = set(combinations(V, 2))
def edge(i,j):
    return min(i,j), max(i,j)
def mask(xs):
    return sum(1 << i for i in xs)
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def adj(es):
    a = [0]*24
    for i,j in es:
        a[i] |= 1<<j
        a[j] |= 1<<i
    return a
def matcher(a):
    @cache
    def p(s):
        if not s:
            return True
        b = s & -s
        t = s ^ b
        return any(p(t ^ (1<<j)) for j in bits(t & a[b.bit_length()-1]))
    return p
@cache
def parts(n,k,lo=1):
    if k == 0:
        return [()] if n == 0 else []
    return [(v,)+r for v in range(lo,n+1,2) for r in parts(n-v,k-1,v)]

def cut13(h,f,accessible):
    pf = matcher(f)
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
                if cn.bit_count() < 13-k:
                    continue
                for cs in combinations(bits(cn),13-k):
                    C = mask(cs)
                    # A near-PM on F and a PM on C force a 5-matching
                    # in Y, leaving a vertex z. Every C-z edge must be
                    # absent in G, as (F+C)-c is bad for every c in C.
                    # Dirac bounds justify the two minimum-degree tests
                    # (add a universal vertex in the odd case).
                    near = (k-1-(9-len(cs)) >= k//2 or
                            any(pf(F ^ (1<<i)) for i in fs) or F == BM or
                            (k == 9 and F & BM == BM and
                             bool(F & ~BM & accessible)))
                    if not near or not (len(cs)-1-(9-k) >= len(cs)//2 or pf(C)):
                        continue
                    Y = full ^ (F|C)
                    if all((f[z] & C) or (h[z] | C).bit_count() > 9
                           for z in bits(Y)):
                        return (fs,cs)
    return None

def analyze(sizes, xgroup):
    rows = []
    pos = 0
    for a in sizes:
        rows.append(tuple(range(pos,pos+a)))
        pos += a
    slack = []
    pos = 12
    for i in range(len(rows)):
        if i == xgroup:
            slack.append((4,pos))
            pos += 1
        else:
            slack.append((pos,pos+1))
            pos += 2
    H0 = {(i,j) for i in range(5) for j in B if (i,j)!=(4,5)}
    for rr,pp in zip(rows,slack):
        H0.update(edge(r,p) for r,p in product(rr,pp))
    for pp,qq in combinations(slack,2):
        H0.update(edge(i,j) for i,j in product(pp,qq))
    h0 = adj(H0)
    if max(s.bit_count() for s in h0)>9 or (h0[4]&h0[5]).bit_count()>2:
        return {"base illegal":1}, []
    keep = {(4,5)} | set(combinations(range(4),2))
    fixed0 = adj(keep | {ij for ij in E-H0 if any(h0[i].bit_count()==9 for i in ij)})
    # Every slack vertex here is assumed to have some G-neighbor in B.
    access = mask({4} | set(i for pp in slack for i in pp))
    if cut13(h0,fixed0,access):
        return {"base cut":1}, []
    if len(rows) == 1:
        return {"base open":1}, []
    # Necessity: choose one ordinary G-edge with disjoint slack pairs.
    # Since a B-containing witness would need both of one row's disjoint
    # slack vertices B-blind, this witness omits b in D=B. Flipping two
    # alternating paths then requires the full cross between these pairs
    # in H. The same applies to every pair of distinct row classes.
    u,v = rows[0][0],rows[1][0]
    P,Q = slack[0],slack[1]
    uv = edge(u,v)
    tally = Counter()
    opened = []
    for t in range(6):
        for a in range(1,13-t,2):
            for b in range(1,13-t-a+1,2):
                for neutral in parts(12-t-a-b,t):
                    sizes0 = (a,b)+neutral
                    for nq,np in product(range(min(2,a-1)+1),range(min(2,b-1)+1)):
                        cols = (a-1-nq,b-1-np)+neutral
                        nb = sum(cols)
                        if nb>6:  # the omitted B vertex is not in the barrier either
                            continue
                        for qsub,psub in product(combinations(Q,nq),combinations(P,np)):
                            if nq==1 and 4 not in Q and qsub[0]!=Q[0]:
                                continue
                            if np==1 and 4 not in P and psub[0]!=P[0]:
                                continue
                            for yg in range(-1,len(sizes0)):
                                if yg>=0 and not cols[yg]:
                                    continue
                                if yg>2 and neutral[yg-2]==neutral[yg-3]:
                                    continue
                                groups = [[u,*qsub],[v,*psub]]+[[] for _ in neutral]
                                ib = 6
                                for i,k in enumerate(cols):
                                    if i==yg:
                                        groups[i].append(5)
                                        k-=1
                                    groups[i].extend(range(ib,ib+k))
                                    ib+=k
                                H = H0.copy()
                                for aa,bb in combinations(groups,2):
                                    H.update(edge(i,j) for i,j in product(aa,bb) if edge(i,j)!=uv)
                                h = adj(H)
                                if max(s.bit_count() for s in h)>9 or H&keep:
                                    continue
                                if (h[4]&h[5]).bit_count()>2:
                                    continue
                                tally["legal"]+=1
                                g = [full ^ (1<<i) ^ s for i,s in enumerate(h)]
                                p = matcher(g)
                                if not all(p(BM ^ (1<<i)) for i in B):
                                    continue
                                tally["D full"]+=1
                                nonbar = mask(i for grp in groups for i in grp)
                                # All four slack vertices must be in the witness;
                                # otherwise the two simultaneous endpoint blocks
                                # demanded by the alternating paths cannot occur.
                                compulsory = mask(P+Q) & ~nonbar
                                k = t-compulsory.bit_count()
                                if k<0:
                                    continue
                                pool = full ^ (nonbar|compulsory)
                                S = next((s for more in combinations(bits(pool),k)
                                          if (s := nonbar|compulsory|mask(more)) & BM != BM
                                          and p(s) and p(full^s)), None)
                                if S is None:
                                    continue
                                tally["eligible"]+=1
                                f = adj(keep | {ij for ij in E-H if any(
                                    h[i].bit_count()==9 for i in ij)})
                                if cut13(h,f,access):
                                    tally["cut"]+=1
                                else:
                                    tally["open"]+=1
                                    opened.append((groups,hex(S),sorted(H-H0)))
    return dict(tally),opened

for sizes in [(4,),(3,1),(2,2),(2,1,1),(1,1,1,1)]:
    choices = [-1]+[i for i in range(len(sizes)) if not i or sizes[i]!=sizes[i-1]]
    for xg in choices:
        counts, opens = analyze(sizes,xg)
        print("multiplicities",sizes,"x-group",xg,counts,flush=True)
        for obj in opens[:3]:
            print("  surviving forced groups, half, extra H:",obj,flush=True)
```
