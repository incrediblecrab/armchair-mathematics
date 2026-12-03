```python
from collections import Counter
from time import monotonic

# For J=ab, distinguish "both kinds of discarded edges exist but have
# zero defect" from "the two kinds never even occur at the same bottom".
H = 34
A = ((2,-3,0),(-1,2,-2),(0,-1,2))
S = "abc"
unit = ((1,0,0),(0,1,0),(0,0,1))
def bits(n):
    while n:
        b = n & -n
        yield b.bit_length()-1
        n ^= b

def mul(g,h):
    return ((g[0]+g[1]*h[0])%6, g[1]*h[1])
D = [(0,1)]
dw = [""]
di = {D[0]:0}
gen = ((0,-1),(1,-1))
for i,g in enumerate(D):
    for s,t in zip("ab",gen):
        h = mul(g,t)
        if h not in di:
            di[h] = len(D)
            D.append(h)
            dw.append(dw[i]+s)
prod = [[di[mul(g,h)] for h in D] for g in D]
long = max(range(12),key=lambda i:len(dw[i]))
lift = [prod[di[((-d*eps)%6,eps)]][long] for d,eps in D]
keep = [sum(1<<j for j,t in enumerate(gen)
            if len(dw[prod[k][di[t]]])<len(dw[k])) for k in lift]
assert [k for k in range(12) if keep[k]==3]==[0]
name = ("-","a","b","ab")

start = monotonic()
wt = [unit[2]]
idx = {wt[0]:0}
root = [(unit[0],unit[1])]
L,word,par = [0],[""],[None]
step,corr = [],[]
layers = [[] for _ in range(H-5)]
for v,p in enumerate(wt):
    layers[L[v]].append(v)
    row,fix = [],[]
    for s in range(3):
        q = tuple(p[i]-p[s]*A[i][s] for i in range(3))
        if q not in idx and L[v]<H-6:
            idx[q] = len(wt)
            wt.append(q)
            rr = []
            for t in root[v]:
                a = list(t)
                a[s] -= sum(A[s][i]*t[i] for i in range(3))
                rr.append(tuple(a))
            root.append(tuple(rr))
            L.append(L[v]+1)
            word.append(S[s]+word[v])
            par.append((v,s))
        u = idx.get(q,-1)
        row.append(u)
        if u==v:
            assert root[v].count(unit[s])==1
            fix.append(di[gen[root[v].index(unit[s])]])
        else:
            assert u<0 or abs(L[u]-L[v])==1
            fix.append(0)
    step.append(row)
    corr.append(fix)

N = len(wt)
up = [0]*N
by = [[0]*N for _ in name]
down,ideal = [],[]
for v in range(N):
    ds = []
    if v:
        p,s = par[v]
        ds = [12*p]
        for t in down[p]:
            u,k = divmod(t,12)
            ds.append(12*step[u][s]+prod[corr[u][s]][k])
    assert len(set(t//12 for t in ds))==L[v]
    b = bv = 1<<v
    for t in ds:
        u,k = divmod(t,12)
        assert 0<=u<v and L[u]+len(dw[k])<L[v]
        up[u] |= bv
        by[keep[k]][u] |= bv
        if L[u]+1==L[v]:
            b |= ideal[u]
    ideal.append(b)
    down.append(ds)

def maxword(v):
    return word[v]+dw[long]

examples = {}
pairs = zero = need = fail = both_zero = both_need = 0
opportunities, active_retention, positive_edges = Counter(), Counter(), Counter()
for h,vs in enumerate(layers):
    for w in vs:
        B = ideal[w]
        pairs += B.bit_count()
        pos = closure = 0
        zeros = []
        for u in bits(B):
            q = L[u]+(up[u]&B).bit_count()-h
            assert q>=0
            if q:
                pos |= 1<<u
                closure |= ideal[u]
            else:
                zeros.append(u)
                if (by[1][u]&B) and (by[2][u]&B):
                    both_zero += 1
                    examples.setdefault("first zero with both singleton-only edge kinds",(u,w))
        zero += len(zeros)
        for x in bits(closure & ~pos):
            need += 1
            avail = tuple(name[k] for k in range(4) if by[k][x]&B)
            retained = tuple(name[k] for k in range(4) if by[k][x]&pos)
            opportunities[avail] += 1
            active_retention[retained] += 1
            for k in range(4):
                positive_edges[name[k]] += (by[k][x]&pos).bit_count()
            examples.setdefault("first detection interval",(x,w))
            if "a" in avail or "b" in avail:
                examples.setdefault("first active with a singleton-only edge",(x,w))
            if "a" in avail and "b" in avail:
                both_need += 1
                examples.setdefault("first active with both singleton-only edge kinds",(x,w))
            if "ab" not in retained:
                fail += 1
                examples.setdefault("first FAILURE",(x,w))
    if h+6 in (19,26,32,H):
        print("radius",h+6,"tops",sum(map(len,layers[:h+1])),"pairs",pairs,
              "zero",zero,"zero with both singleton-only edge kinds",both_zero,
              "need",need,"need with both singleton-only edge kinds",both_need,
              "fail",fail,"all-up profiles at active bottoms",dict(opportunities),
              "positive-up profiles",dict(active_retention),
              "positive edges",dict(positive_edges),"sec",round(monotonic()-start,1),
              flush=True)
    if h+6==32:
        assert (pairs,zero,need,fail)==(7079207,2532685,7072,0)

# Independent audit of the examples in the full group. Build I_w directly
# from reduced subwords of w using integer matrices, not the weight orbit.
E = (1,0,0,0,1,0,0,0,1)
def right(g,s):
    return tuple(g[3*j+i]-A[s][j]*g[3*s+i] for j in range(3) for i in range(3))
def matrix(w):
    g = E
    for c in w:
        g = right(g,S.index(c))
    return g
def audit(x,w):
    wx,ww = maxword(x),maxword(w)
    X,W = matrix(wx),matrix(ww)
    B = ideal[w]
    prev = {E:None}
    for c in ww:
        s = S.index(c)
        for g in list(prev):
            if min(g[3*s:3*s+3])>=0:
                u = right(g,s)
                if u not in prev:
                    prev[u] = (g,s)
    assert len(prev)==12*B.bit_count()
    ds,degree,lens,wr = {},Counter(),{},{}
    for v,pair in prev.items():
        if pair is None:
            ds[v],lens[v],wr[v] = [],0,""
        else:
            p,s = pair
            ds[v] = [right(u,s) for u in ds[p]]+[p]
            lens[v],wr[v] = lens[p]+1,wr[p]+S[s]
        assert len(set(ds[v]))==lens[v] and all(u in prev for u in ds[v])
        degree[v] += len(ds[v])
        degree.update(ds[v])
    U = {v for v in prev if X in ds[v]}
    projected = {}
    for y in bits(up[x]&B):
        k = next(t%12 for t in down[y] if t//12==x)
        image = word[y]+dw[lift[k]]
        G = matrix(image)
        assert G not in projected and G in U
        d = 6+L[y]+(up[y]&B).bit_count()
        assert d==degree[G] and len(image)==lens[G]
        mask = sum(1<<s for s in (0,1) if max(G[3*s:3*s+3])<=0)
        assert mask==keep[k]
        projected[G] = (image,lens[G],degree[G],name[mask])
    assert set(projected)==U and degree[X]==lens[W]==len(ww)
    # Recover the witness independently in the full interval via covers.
    above = {X}
    for g in sorted(prev,key=lens.get):
        if any(u in above and lens[u]+1==lens[g] for u in ds[g]):
            above.add(g)
    wit = min((g for g in above if degree[g]>len(ww)),key=lambda g:(lens[g],wr[g]),default=None)
    return dict(x=wx,w=ww,Lx=lens[X],Lw=lens[W],full_ideal=len(prev),dx=degree[X],
                witness=None if wit is None else (wr[wit],lens[wit],degree[wit]),
                all_actual_up=sorted(projected.values(),key=lambda z:(z[1],z[0])))
for x,w in dict.fromkeys(examples.values()):
    print([tag for tag,v in examples.items() if v==(x,w)],audit(x,w),flush=True)
```
