```python
from math import comb
from collections import deque, Counter
from time import monotonic

P = 2470802868028531

def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def test(L, R):
    # Checkpoints 30-L, 30, 30+R. Seeds are right-justified within
    # each interval. For any path paired with a seed, both the maximum
    # excess and the minimum dominance margin are tested at endpoints.
    # l=number of zeros immediately left of the split, b=ones right.
    d = 2
    og = [(u,v) for u in range(-d,d+1) for v in range(-d,d+1) if min(u,v)<0]
    pg = [(u,v) for u in range(d+1) for v in range(d+1)]
    Z = (L+1)*(R+1)
    def z(l,b):
        return l*(R+1)+b
    rect = {}
    for l in range(L+1):
        for b in range(R+1):
            rect[l,b] = ((1<<(b+1))-1) << z(l,0)
            if l:
                rect[l,b] |= rect[l-1,b]
    def upper(l,b,t):
        return min(L,L-l+t-1),min(R,R-b+t-1)

    X, Y = Counter(), Counter()
    for l in range(L+1):
        for a in range(31-L):
            X[l,min(d,a+L-l-21)] += comb(30-L,a)*comb(L,l)
    for b in range(R+1):
        for c in range(33-R):
            Y[b,min(d,10-b-c)] += comb(R,b)*comb(32-R,c)
    pwt = [X[l,u]*Y[b,v] for u,v in pg for l in range(L+1) for b in range(R+1)]
    assert sum(pwt)==P
    w, typ = {}, {}
    for g,(u,v) in enumerate(og):
        for l in range(L+1):
            for b in range(R+1):
                m = X[l,u]*Y[b,v]
                if m and max(0,2*l-L,2*b-R)>=-2*min(u,v):
                    i = g*Z+z(l,b)
                    w[i],typ[i] = m,(u,v,l,b)
    if not w:
        return (0,0,0,0,0,None)
    A0 = sum(1<<i for i in w)
    B, forced = {}, {}
    for i,(u,v,l,b) in typ.items():
        bad = 0
        for g,(a,c) in enumerate(og):
            t = -min(u+a,v+c)
            if t>0:
                bad |= rect[upper(l,b,t)] << (g*Z)
        B[i] = bad & A0
        assert not B[i] & (1<<i)
        adj = []
        for a in range(-u):
            adj.append(pg.index((a,d))*Z+z(*upper(l,b,-u-a)))
        for c in range(-v):
            adj.append(pg.index((d,c))*Z+z(*upper(l,b,-v-c)))
        forced[i] = tuple(set(adj))

    # Integer lexicographic objective: first maximize additions-deletions;
    # then maximize number of selected saturated types. This distinguishes
    # a strict local maximum from another family tying the product.
    scale = len(w)+1
    val = {i:x*scale+1 for i,x in w.items()}
    inf = sum(val.values())+1
    m = len(pwt)
    static = []
    for g,(u,v) in enumerate(pg):
        for l in range(L+1):
            for b in range(R+1):
                j = g*Z+z(l,b)
                if l: static.append((j,j-R-1))
                if b: static.append((j,j-1))
                if u: static.append((j,j-(d+1)*Z))
                if v: static.append((j,j-Z))

    def flow(A):
        active = list(indices(A))
        source = m+len(active)
        sink = source+1
        adj = [[] for _ in range(sink+1)]
        to,res = [],[]
        def edge(i,j,c):
            e = len(to)
            adj[i].append(e)
            adj[j].append(e+1)
            to.extend((j,i))
            res.extend((c,0))
        for i,j in static:
            edge(i,j,inf)
        for j,c in enumerate(pwt):
            if c:
                edge(j,sink,c*scale)
        total = 0
        for j,i in enumerate(active,m):
            edge(source,j,val[i])
            total += val[i]
            for k in forced[i]:
                edge(j,k,inf)
        while True:
            level = [-1]*len(adj)
            level[source] = 0
            q = deque([source])
            while q:
                i = q.popleft()
                if 0<=level[sink]<=level[i]:
                    continue
                for e in adj[i]:
                    j = to[e]
                    if res[e] and level[j]<0:
                        level[j] = level[i]+1
                        q.append(j)
            if level[sink]<0:
                return total,sum(1<<i for j,i in enumerate(active,m) if level[j]>=0)
            ptr = [0]*len(adj)
            def dfs(i,f):
                if i==sink:
                    return f
                while ptr[i]<len(adj[i]):
                    e = adj[i][ptr[i]]
                    j = to[e]
                    if level[j]==level[i]+1 and res[e]:
                        h = dfs(j,min(res[e],f))
                        if h:
                            res[e] -= h
                            res[e^1] += h
                            return h
                    ptr[i] += 1
                return 0
            while (h := dfs(source,inf)):
                total -= h

    def common(A,y):
        for i in indices(y):
            A &= B[i]
            if not A:
                break
        return A

    best,Sbest,calls = 0,0,0
    stack = [A0]
    while stack:
        A = stack.pop()
        ub,S = flow(A)
        calls += 1
        if ub<=best:
            continue
        heads = sorted({B[i]&S for i in indices(S) if B[i]&S},
                       key=lambda t:(-t.bit_count(),t))
        if not heads:
            best,Sbest = ub,S
            continue
        heads = list(dict.fromkeys(heads[:6]+heads[::max(1,len(heads)//7)][:7]))
        guesses = set(heads)
        guesses.update(a&b for j,a in enumerate(heads) for b in heads[:j] if a&b)
        keymax = (0,0,0)
        for y in sorted(guesses):
            x = common(A,y)
            if x&S:
                y = common(A,x)
                h,k = (x&S).bit_count(),(y&S).bit_count()
                key = min(h,k),h*k,min(x.bit_count(),y.bit_count())
                if key>keymax:
                    keymax,side = key,(x,y)
        assert keymax[0]>0
        stack.extend(A & ~x for x in side)

    delta,ntypes = divmod(best,scale)
    add = sum(w[i] for i in indices(Sbest))
    assert Sbest.bit_count()==ntypes
    # Independent direct loss count for every nonempty winner.
    if ntypes:
        chosen = [typ[i] for i in indices(Sbest)]
        loss = 0
        for j,mult in enumerate(pwt):
            if not mult: continue
            a,c = pg[j//Z]
            e,f = divmod(j%Z,R+1)
            if any(max(0,l+e-L,b+f-R)<-min(u+a,v+c) for u,v,l,b in chosen):
                loss += mult
        assert add-loss==delta
        assert all(max(0,l+e-L,b+f-R)>=-min(u+a,v+c)
                   for u,v,l,b in chosen for a,c,e,f in chosen)
    witness = [typ[i] for i in indices(Sbest)] if delta else None
    return delta,ntypes,add,calls,len(w),witness

start = monotonic()
pairs = [(l,r) for l in range(1,19) for r in range(1,21)]
# Cover short, long, and asymmetric arms early if the time cap binds.
from random import Random
Random(621212).shuffle(pairs)
pairs = [(2,2),(4,4),(12,14),(18,20)] + [t for t in pairs if t not in {(2,2),(4,4),(12,14),(18,20)}]
stats = Counter()
ties = []
for k,(l,r) in enumerate(pairs):
    if monotonic()-start>242:
        break
    delta,n,add,calls,types,witness = test(l,r)
    stats["completed"] += 1
    stats["flows"] += calls
    stats["types"] += types
    if delta:
        print("POSITIVE",l,r,"net,add,loss,size",delta,add,add-delta,P+delta,
              "saturated (u,v,l,b) seed types",witness,flush=True)
        break
    if n:
        ties.append((l,r,n,add))
    if k<4 or (k+1)%60==0:
        print("checkpoint",k+1,(l,r),delta,n,add,"flows",calls,
              "elapsed",round(monotonic()-start,1),flush=True)
print("totals",dict(stats),"nonempty ties (L,R,types,add=loss)",ties,flush=True)
```
