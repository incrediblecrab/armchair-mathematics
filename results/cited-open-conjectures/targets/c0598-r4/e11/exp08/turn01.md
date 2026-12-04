```python
from itertools import combinations
from collections import Counter
from time import monotonic

# p(x,y)=5*x+y, q(x,y)=25+5*x+y, coordinates in F_5.
V = range(50)
F = (1 << 50) - 1
def tr(v, a, b):
    return 25*(v//25) + 5*((v//5+a)%5) + (v+b)%5
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z

H = [0]*50
def edge(u,v):
    H[u] |= 1 << v
    H[v] |= 1 << u
for x in range(5):
    for y in range(5):
        p = 5*x+y
        edge(p,tr(p,0,1))
        edge(p+25,tr(p+25,0,2))
        for t in range(5):
            edge(p,25+5*t+(y+(t-x)**2)%5)
assert all(h.bit_count()==7 for h in H)
pairs = list(combinations(range(7),2))
ns = [list(bits(H[0])), list(bits(H[25]))]
label = [[-1]*50 for _ in V]
orbit = [[0]*50 for _ in range(42)]
for u,v in combinations(V,2):
    if H[u] >> v & 1:
        assert H[u] & H[v] == 0
        continue
    (c,) = bits(H[u]&H[v])
    s = c//25
    i,j = sorted(ns[s].index(tr(w,-(c//5),-(c%5))) for w in (u,v))
    l = 21*s+pairs.index((i,j))
    label[u][v] = label[v][u] = l
    orbit[l][u] |= 1 << v
    orbit[l][v] |= 1 << u

def partitions(p=(0,)):
    if len(p)==7:
        yield p
    else:
        for i in range(max(p)+2):
            yield from partitions(p+(i,))
P = list(partitions())
assert len(P)==877
B = (1<<877)-1
eq = [sum(1<<a for a,p in enumerate(P) if p[i]==p[j]) for i,j in pairs]
overlay = [[],[]]
for s in (0,1):
    for p in P:
        h = H.copy() if s==0 else [0]*50
        for n,(i,j) in enumerate(pairs):
            if p[i]==p[j]:
                o = orbit[21*s+n]
                h = [x|y for x,y in zip(h,o)]
        overlay[s].append(h)

def path7(g):
    def ext(v,allowed,left):
        z = g[v]&allowed
        if not z:
            return
        if left==1:
            return (v,(z&-z).bit_length()-1)
        nxt = allowed & ~(g[v] | 1<<v)
        for w in bits(z):
            tail = ext(w,nxt,left-1)
            if tail is not None:
                return (v,)+tail
    for v in (0,25):  # the 25 simultaneous translations preserve the model
        path = ext(v,F,6)
        if path is not None:
            return path

def dominating(g):
    cl = [m|1<<v for v,m in enumerate(g)]
    for v in (0,25):
        rem = F & ~cl[v]
        if not rem:
            return (v,)
        avail = [u for u in V if u!=v]
        avail.sort(key=lambda u: -(cl[u]&rem).bit_count())
        for i,u in enumerate(avail):
            rem2 = rem & ~cl[u]
            if not rem2:
                return v,u
            for j in range(i+1,len(avail)):
                w = avail[j]
                rem3 = rem2 & ~cl[w]
                if not rem3:
                    return v,u,w
                for t in avail[j+1:]:
                    if not rem3 & ~cl[t]:
                        return v,u,w,t

def local(g):
    cl = [m|1<<v for v,m in enumerate(g)]
    for r in (0,25):
        for d in combinations([u for u in V if u!=r],4):
            a,b,c,e = d
            if not H[r] & ~(cl[a]|cl[b]|cl[c]|cl[e]):
                return r,d
    return None

live = [B]*877
checked = cut = free = 0
domsizes = Counter()
undominated = []
examples = []
start = monotonic()
for i in range(877):
    while live[i]:
        j = (live[i]&-live[i]).bit_length()-1
        g = [a|b for a,b in zip(overlay[0][i],overlay[1][j])]
        path = path7(g)
        checked += 1
        if path is None:
            free += 1
            d = dominating(g)
            if d is None:
                bad = local(g)
                undominated.append((i,j,P[i],P[j],bad))
            else:
                # Any r outside D witnesses local failure, and the initial W_4
                # row for D (padded if necessary) is already empty.
                domsizes[len(d)] += 1
            if len(examples)<8:
                examples.append((i,j,P[i],P[j],d))
            live[i] ^= 1<<j
        else:
            ok = [B,B]
            for a,b in combinations(range(7),2):
                v,w = path[a],path[b]
                on = b==a+1
                assert bool(g[v] & 1<<w)==on
                l = label[v][w]
                if l>=0:
                    m = eq[l%21]
                    ok[l//21] &= m if on else B^m
                else:
                    assert on
            assert ok[0]>>i&1 and ok[1]>>j&1
            keep = B^ok[1]
            for row in bits(ok[0] & ~((1<<i)-1)):
                live[row] &= keep
            cut += 1
        if checked%100==0 and monotonic()-start>235:
            break
    if live[i]:
        break
remaining = sum(m.bit_count() for m in live)
print("partition pairs",877**2,"classified",877**2-remaining,"still live",remaining)
print("P7 witnesses used",cut,"pairs certified to contain P7",877**2-remaining-free)
print("P7-free",free,"first dominating certificate sizes",dict(domsizes))
print("P7-free without 4-domination",len(undominated),"first cases (including local obstruction)",undominated[:12])
print("path-free examples with cop placements",examples)
print("neighbor ordering",ns,"elapsed",round(monotonic()-start,2))
```
