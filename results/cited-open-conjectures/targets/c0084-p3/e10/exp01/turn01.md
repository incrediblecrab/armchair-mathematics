```python
from collections import Counter, defaultdict

def rs(p, s):
    a,b,c,d = p
    return ((d-4,b,c,a+4), (b,a,c,d), (a,c,b,d), (a,b,d,c))[s]

W = [(1,2,3,4)]
idx = {W[0]: 0}
L, supp, parent, step = [0], [0], [None], []
for i,p in enumerate(W):
    if L[i] == 22:
        break
    row = []
    for s in range(4):
        v = rs(p,s)
        if v not in idx:
            idx[v] = len(W)
            W.append(v)
            L.append(L[i]+1)
            supp.append(supp[i] | (1<<s))
            parent.append((i,s))
        row.append(idx[v])
    step.append(row)

N = len(W)
B = [1<<i for i in range(N)]
I, down, up = B.copy(), [[] for _ in W], [0]*N
for v,p in enumerate(W):
    assert L[v] == sum(abs((p[j]-p[i])//4) for j in range(4) for i in range(j))
    if not v:
        continue
    a,s = parent[v]
    # Delete one letter, retaining products even if the remaining word is not reduced.
    down[v] = [a] + [step[u][s] for u in down[a]]
    assert len(set(down[v])) == L[v]
    for u in down[v]:
        assert L[u] < L[v]
        up[u] |= B[v]
        if L[u]+1 == L[v]:
            I[v] |= I[u]

def ids(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def desc(p):
    a,b,c,d = p
    return (d>a+4) | ((a>b)<<1) | ((b>c)<<2) | ((c>d)<<3)

J = 10
DR = list(map(desc,W))
M = sum(B[v] for v in range(N) if DR[v]&J == J)

def label(x,y):
    i = next(i for i in range(4) if W[x][i] != W[y][i])
    a,b = sorted((W[x][i],W[y][i]))
    k = (a-1)//4
    a,b = a-4*k,b-4*k
    assert tuple(h+b-a if (h-a)%4==0 else h+a-b if (h-b)%4==0 else h
                 for h in W[x]) == W[y]
    return a,b

def plane(x,y):
    a,b = label(x,y)
    return tuple(sorted((a%4,b%4)))

def profile(w):
    iv = I[w]
    degree, pos, below_pos = {}, 0, 0
    for v in ids(iv):
        d = L[v] + (up[v]&iv).bit_count()
        assert d >= L[w]
        degree[v] = d
        if d > L[w]:
            pos |= B[v]
            below_pos |= I[v]
    return degree,pos,below_pos

def cert(w,x,degree,pos):
    el = sorted(ids(up[x]&M&I[w]), key=lambda y:(L[y],W[y]))
    witnesses = [z for z in ids(pos) if I[z]&B[x]]
    print("CERT w,x,Lw,Lx,|Iw|,dx,#full witnesses:",
          W[w],W[x],L[w],L[x],I[w].bit_count(),degree[x],len(witnesses))
    print("eligible (left label, window, gain, full degree):",
          [(label(x,y),W[y],L[y]-L[x],degree[y]) for y in el])
    if witnesses:
        z = min(witnesses,key=lambda z:(L[z],W[z]))
        print("shortest witness (window,length,degree):",W[z],L[z],degree[z])

seeds = []
base, slice_edges, old_fail = Counter(), Counter(), []
for w in range(N):
    if L[w]>18 or DR[w]!=J or supp[w]!=15:
        continue
    deg,pos,below = profile(w)
    starts = I[w]&M
    zero = starts & ~pos
    decisive = zero & below
    for key,n in (("tops",1),("starts",starts.bit_count()),("zero",zero.bit_count()),
                  ("decisive",decisive.bit_count())):
        base[key] += n
    for x in ids(decisive):
        D = up[x]&pos&M
        if not D:
            old_fail.append((w,x))
            continue
        planes = {plane(x,y) for y in ids(D)}
        outside = 0
        for z in ids(up[x]&pos&~M):
            h = plane(x,z)
            inside, other = h in planes, bool(planes-{h})
            slice_edges[inside,other] += 1
            outside += not inside
        if all(L[y]>L[x]+1 for y in ids(D)):
            seeds.append((w,x,D,outside,tuple(deg[y] for y in ids(D))))

print("baseline:",dict(base),"zero decisive without detector:",len(old_fail))
print("forbidden edges by (has inside,has outside):",dict(slice_edges))
print("seed histogram (Lw,number of detectors,has outside-only edge):",
      sorted(Counter((L[w],D.bit_count(),bool(o)) for w,x,D,o,ds in seeds).items()))
print("outside-only edges supported by seeds:",sum(o for w,x,D,o,ds in seeds))
groups = defaultdict(list)
for w,x,D,o,ds in seeds:
    groups[w].append((W[x],D.bit_count(),o))
for w in sorted(groups,key=lambda w:(L[w],W[w])):
    print("SEEDS",L[w],W[w],sorted(groups[w]))
if seeds:
    w,x,*_ = min(seeds,key=lambda s:(L[s[0]],L[s[1]],W[s[0]],W[s[1]]))
    d,p,_ = profile(w)
    cert(w,x,d,p)

seeds.sort(key=lambda s:(s[2].bit_count(),L[s[0]],W[s[0]],W[s[1]]))
ext_counts, outcomes, gains, dedup = Counter(), Counter(), Counter(), {}
examples, tested_tops = {}, set()
for v in range(N):
    if not (19<=L[v]<=22 and DR[v]&J==J):
        continue
    relevant = [s for s in seeds if L[v]-L[s[0]]<=4 and I[v]&B[s[0]]]
    if not relevant:
        continue
    tested_tops.add(v)
    deg,pos,below = profile(v)
    for w,x,D,o,oldd in relevant:
        k = L[v]-L[w]
        ext_counts[k,"extensions"] += 1
        key = (v,x)
        delta = I[v] & ~I[w]
        gx = (up[x]&delta).bit_count()
        assert deg[x]-L[v] == gx-k
        if deg[x] != L[v]:
            dedup[key] = "positive start"
            continue
        ext_counts[k,"zero"] += 1
        for y,dy in zip(ids(D),oldd):
            gy = (up[y]&delta).bit_count()
            assert deg[y]-L[v] == dy-L[w]+gy-k
            gains[k,dy-L[w],gy] += 1
        now = up[x]&M&pos
        witness = bool(below&B[x])
        surviving = now&D
        old_newly_positive = now&I[w]&~D
        newly_admitted = now&~I[w]
        state = ("regular above" if not witness else
                 "failure" if not now else
                 "old detector survives" if surviving else "replacement only")
        assert key not in dedup or (dedup[key]=="regular above") == (not witness)
        dedup[key] = "decisive with detector" if now else state
        ext_counts[k,state] += 1
        outcomes[k,bool(surviving),bool(old_newly_positive),bool(newly_admitted),witness] += 1
        if not surviving:
            rank = (L[v],D.bit_count(),L[x],W[v],W[x],W[w])
            if state not in examples or rank < examples[state][0]:
                examples[state] = rank,(w,x,D,v,gx)
print("extension tops:",len(tested_tops),"by length:",sorted(Counter(L[v] for v in tested_tops).items()))
print("extension triples by (gain,status):",sorted(ext_counts.items()))
print("distinct (new top,start):",dict(Counter(dedup.values())))
print("zero triples by (gain,old detector survives,old zero becomes detector,new vertex detects,full witness):",
      sorted(outcomes.items()))
print("old detectors at zero extensions by (k,old defect,g):",sorted(gains.items()))
for state,(_, (w,x,D,v,gx)) in examples.items():
    d,p,_ = profile(w)
    e,r,_ = profile(v)
    print("EXTENSION EXAMPLE",state,"old w",W[w],"old L",L[w],"g(x)",gx,
          "old detectors (window,old d,new d,g):",
          [(W[y],d[y],e[y],e[y]-d[y]) for y in ids(D)])
    cert(v,x,e,r)
for w,x in old_fail[:1]:
    d,p,_ = profile(w)
    cert(w,x,d,p)
```
