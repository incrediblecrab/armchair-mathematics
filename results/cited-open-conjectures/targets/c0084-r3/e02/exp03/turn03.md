```python
from collections import Counter
from time import monotonic

# Same split-detector test, now comparing all three two-descent sets in
# the (6,4,2) triangle. Each upper deletion retains its dihedral factor.
A = ((2,-3,0),(-1,2,-2),(0,-1,2))
S = "abc"
unit = tuple(tuple(int(i == j) for j in range(3)) for i in range(3))

def bits(n):
    while n:
        t = n & -n
        yield t.bit_length()-1
        n ^= t

def search(J, m, H):
    start = monotonic()
    j1,j2 = J
    label = S[j1]+S[j2]
    def maskname(d):
        return "".join(S[j] for i,j in enumerate(J) if d & (1<<i)) or "-"
    # Abstract dihedral normal form (rotation, sign), including m=2.
    def prod(g,h):
        return ((g[0]+g[1]*h[0]) % m, g[1]*h[1])
    D = [(0,1)]
    dw = [""]
    index = {D[0]:0}
    sg = ((0,-1),(1,-1))
    for k,g in enumerate(D):
        for j,s in zip(J,sg):
            h = prod(g,s)
            if h not in index:
                index[h] = len(D)
                D.append(h)
                dw.append(dw[k]+S[j])
    nD = len(D)
    times = [[index[prod(g,h)] for h in D] for g in D]
    long = max(range(nD),key=lambda k:len(dw[k]))
    assert nD == 2*m and len(dw[long]) == m
    lift = [times[index[((-d*eps)%m,eps)]][long] for d,eps in D]
    keep = [sum(1<<i for i,s in enumerate(sg)
                if len(dw[times[k][index[s]]]) < len(dw[k])) for k in lift]
    assert [k for k in range(nD) if keep[k]==3] == [0]

    R = H-m
    pts = [unit[3-j1-j2]]
    idx = {pts[0]:0}
    root = [(unit[j1],unit[j2])]
    length,word,parent = [0],[""],[None]
    layer = [[] for _ in range(R+1)]
    step,corr = [],[]
    for v,p in enumerate(pts):
        h = length[v]
        layer[h].append(v)
        row,kk = [],[]
        for s in range(3):
            q = tuple(p[i]-p[s]*A[i][s] for i in range(3))
            if q not in idx and h < R:
                idx[q] = len(pts)
                pts.append(q)
                rr = []
                for t in root[v]:
                    a = list(t)
                    a[s] -= sum(A[s][i]*t[i] for i in range(3))
                    rr.append(tuple(a))
                root.append(tuple(rr))
                word.append(S[s]+word[v])
                length.append(h+1)
                parent.append((v,s))
            u = idx.get(q,-1)
            row.append(u)
            if u==v:
                assert root[v].count(unit[s])==1
                kk.append(index[sg[root[v].index(unit[s])]])
            else:
                assert u<0 or abs(length[u]-h)==1
                kk.append(0)
        step.append(row)
        corr.append(kk)

    N = len(pts)
    up = [0]*N
    ideal,down = [],[]
    for v in range(N):
        ds = []
        if v:
            p,s = parent[v]
            ds = [p*nD]
            for t in down[p]:
                u,k = divmod(t,nD)
                ds.append(step[u][s]*nD+times[corr[u][s]][k])
        assert len({t//nD for t in ds}) == length[v]
        b = 1<<v
        for t in ds:
            u,k = divmod(t,nD)
            assert 0<=u<v and length[u]+len(dw[k])<length[v]
            up[u] |= 1<<v
            if length[u]+1==length[v]:
                b |= ideal[u]
        if v and (length[v]<=12 or v%97==0):
            alt = ideal[p]
            for u in bits(ideal[p]):
                alt |= 1<<step[u][s]
            assert alt==b
        ideal.append(b)
        down.append(ds)

    def edge(x,y):
        return next((i,t%nD) for i,t in enumerate(down[y],1) if t//nD==x)
    def maxword(v):
        return word[v]+dw[long]
    def certificate(x,w,positive):
        B = ideal[w]
        def degree(u):
            return m+length[u]+(up[u]&B).bit_count()
        def info(y):
            i,k = edge(x,y)
            return (word[y]+dw[lift[k]], length[y]+len(dw[lift[k]]),
                    degree(y), maskname(keep[k]), word[y], i)
        z = next(z for z in bits(positive) if (ideal[z]>>x)&1)
        return dict(x=maxword(x),w=maxword(w),Lw=length[w]+m,dx=degree(x),
                    witness=(maxword(z),degree(z)),
                    positive_images=[info(y) for y in bits(up[x]&positive)],
                    literal_maximal_images=[info(y) for y in bits(up[x]&B)
                                            if edge(x,y)[1]==0])

    pairs = zero = need = fails = ordinary_misses = 0
    profiles, edgecounts, cardinalities = Counter(), Counter(), Counter()
    seen = set()
    for h,vs in enumerate(layer):
        for w in vs:
            B = ideal[w]
            pairs += B.bit_count()
            positive = closure = 0
            for u in bits(B):
                q = length[u]+(up[u]&B).bit_count()-h
                assert q>=0
                if q:
                    positive |= 1<<u
                    closure |= ideal[u]
                else:
                    zero += 1
            for x in bits(closure & ~positive):
                need += 1
                masks = [keep[edge(x,y)[1]] for y in bits(up[x]&positive)]
                profile = tuple(sorted(set(masks)))
                profiles[tuple(map(maskname,profile))] += 1
                edgecounts.update(map(maskname,masks))
                cardinalities[len(masks)] += 1
                ordinary_misses += int(not masks)
                fails += int(3 not in profile)
                # Show an exact certificate for the first genuinely discarded
                # positive image, split singletons with a rescue, or failure.
                tags = []
                if any(k!=3 for k in profile): tags.append("discarded")
                if 1 in profile and 2 in profile: tags.append("both singleton-only masks")
                if 3 not in profile: tags.append("FAILURE")
                for tag in tags:
                    if tag not in seen:
                        seen.add(tag)
                        print(label,tag,certificate(x,w,positive),flush=True)
        if h+m in (14,20,24,28,H):
            print("J",label,"max length",h+m,"tops",sum(map(len,layer[:h+1])),
                  "pairs",pairs,"zero",zero,"need",need,"fail",fails,
                  "no ordinary detector",ordinary_misses,
                  "interval profiles",dict(profiles),"edge retention",dict(edgecounts),
                  "positive neighbor counts",dict(sorted(cardinalities.items())),
                  "seconds",round(monotonic()-start,1),flush=True)
        if h+m==14:
            assert (pairs,zero,need)=={"ab":(310,211,0),"ac":(8517,4579,2),
                                       "bc":(1309,773,0)}[label]

for J,m,H in [((0,2),2,28),((1,2),4,32),((0,1),6,32)]:
    search(J,m,H)
```
