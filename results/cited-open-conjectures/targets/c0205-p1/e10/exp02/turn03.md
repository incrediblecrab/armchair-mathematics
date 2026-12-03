```python
import itertools, random, time
from collections import Counter
import numpy as np

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def transpose(a):
    t = [0]*len(a)
    for i, row in enumerate(a):
        for j in bits(row):
            t[j] |= 1 << i
    return t

def allowed_deletion(a, t, u, v):
    first, last = a[u], t[v]
    common = first & last
    k = 4 - common.bit_count()
    if k <= 0:
        return True
    def robust(av, k):
        x, y = first & av, last & av
        if min(x.bit_count(), y.bit_count()) < k:
            return False
        seen, layers = x, []
        while not x & y:
            layers.append(x)
            nb = 0
            for z in bits(x):
                nb |= a[z]
            x = nb & av & ~seen
            if not x:
                return False
            seen |= x
        if k == 1:
            return True
        b = (x & y) & -(x & y)
        path = b
        for layer in reversed(layers):
            z = t[b.bit_length()-1] & layer
            b = z & -z
            path |= b
        return all(robust(av ^ (1 << z), k-1) for z in bits(path))
    return robust(((1 << len(a))-1) & ~(common | (1 << u) | (1 << v)), k)

def host(n, mode, r):
    a = [0]*n
    protected = set()
    def link(u,v):
        protected.add((u,v))
        a[u] |= 1 << v
    def clique(b):
        mask = sum(1 << x for x in b)
        for x in b:
            a[x] |= mask ^ (1 << x)
    if mode == 0:
        # All reverse arcs, two complete end bags, and four disjoint
        # forward tracks. Sweep a prefix boundary along the tracks:
        # every forward track edge is one of four crossing some boundary.
        L = r.randint(4, min(8,n-4))
        Z = r.randint(4, min(8,n-L))
        left, right = list(range(L)), list(range(n-Z,n))
        clique(left)
        clique(right)
        for i in range(n):
            a[i] |= (1 << i)-1
        paths = [[x] for x in r.sample(left,4)]
        for x in range(L,n-Z):
            r.choice(paths).append(x)
        for p,y in zip(paths,r.sample(right,4)):
            p.append(y)
            for u,v in zip(p,p[1:]):
                link(u,v)
    else:
        cnt = 4 if mode == 1 and n == 16 and r.randrange(5)==0 else 3
        sizes = [4]*cnt
        for _ in range(n-4*cnt):
            sizes[r.randrange(cnt)] += 1
        bags = []
        off = 0
        for s in sizes:
            bag = list(range(off,off+s))
            off += s
            bags.append(bag)
            clique(bag)
        if mode == 1:
            # Lift a bidirected tree. Four independent links in each
            # direction across each tree cut survive three deletions.
            for j in range(1,cnt):
                i = r.randrange(j)
                for x,y in [(i,j),(j,i)]:
                    for u,v in zip(r.sample(bags[x],4),r.sample(bags[y],4)):
                        link(u,v)
        else:
            # Three bags: every proper bag cut has a singleton side.
            # Its four incoming and four outgoing links are matchings.
            tail = [r.sample(b,4) for b in bags]
            head = [r.sample(b,4) for b in bags]
            fwd = r.randrange(5)
            for i in range(3):
                for h in range(4):
                    j = (i+(1 if h < fwd else -1)) % 3
                    link(tail[i][h],head[j][h])
    return a, protected

def minimize(a, protected, rng, order):
    t = transpose(a)
    n = len(a)
    rest = [(u,v) for u,row in enumerate(a) for v in bits(row)
            if (u,v) not in protected]
    rng.shuffle(rest)
    if order:
        pick = list(protected)
        pick.sort()
        rng.shuffle(pick)
        pick = pick[:rng.randint(min(len(pick),n//2),len(pick))]
        H = {u for u,v in pick}
        K = {v for u,v in pick}
        if order == 2:
            H = set(rng.sample(range(n),n//2))
            K = set(rng.sample(range(n),(n+1)//2))
        if order < 3:
            rest.sort(key=lambda e: (e[0] in H) != (e[1] in K))
    while rest:
        if order == 3:
            # Prefer a safe deletion that does not demote a copy from
            # semidegree five to four. Retain shuffled tie order.
            ix = min(range(len(rest)),key=lambda i:
                     int(a[rest[i][0]].bit_count()==5)+int(t[rest[i][1]].bit_count()==5))
            u,v = rest.pop(ix)
        else:
            u,v = rest.pop(0)
        if min(a[u].bit_count(),t[v].bit_count()) == 4:
            continue
        a[u] ^= 1 << v
        t[v] ^= 1 << u
        if not allowed_deletion(a,t,u,v):
            a[u] |= 1 << v
            t[v] |= 1 << u
    return t

pop = np.array([i.bit_count() for i in range(1<<16)],dtype=np.int16)
def repair(a,t):
    n = len(a)
    g = [r | (1<<i) for i,r in enumerate(a)]
    N = np.zeros(1<<n,dtype=np.uint32)
    for i,r in enumerate(g):
        h = 1<<i
        N[h:2*h] = N[:h] | r
    p = pop[:len(N)]
    valid = (p>0) & (p<=n-4)
    gap = pop[N]-p-4
    assert np.all(gap[valid]>=0)
    tight = np.flatnonzero(valid & (gap==0))
    R = sum(1<<i for i in range(n) if not np.any(
        ((tight & (1<<i)) != 0) & ((tight & t[i]) == 0)))
    L = sum(1<<j for j in range(n) if t[j].bit_count()==4)
    assert not (R & L) and all(a[i].bit_count()>4 for i in bits(R))
    adj = [0 if R & (1<<i) else row & ~R & (~L if a[i].bit_count()==4 else -1)
           for i,row in enumerate(g)]
    own = [-1]*n
    def aug(i,seen):
        for j in bits(adj[i]):
            if j not in seen:
                seen.add(j)
                if own[j]<0 or aug(own[j],seen):
                    own[j]=i
                    return True
        return False
    m = sum(aug(i,set()) for i in range(n))
    d = n-R.bit_count()-m
    U = sum(1<<i for i in range(n) if not (R & (1<<i)) and i not in own)
    while True:
        V = 0
        for i in bits(U):
            V |= adj[i]
        W = U
        for j in bits(V):
            assert own[j]>=0
            W |= 1<<own[j]
        if W==U:
            break
        U=W
    assert U.bit_count()-V.bit_count()==d
    return d,list(bits(R)),[(i,j) for j,i in enumerate(own) if i>=0],list(bits(U)),list(bits(V))

def reach(a,u,live):
    seen = x = 1<<u
    while x:
        y=0
        for i in bits(x):
            y |= a[i]
        x=y & live & ~seen
        seen |= x
    return seen

def certify(a):
    n=len(a)
    t=transpose(a)
    full=(1<<n)-1
    ss=[sum(1<<i for i in s) for h in range(4) for s in itertools.combinations(range(n),h)]
    for s in ss:
        av=full^s
        u=next(bits(av))
        assert reach(a,u,av)==reach(t,u,av)==av
    w=[]
    for u,row in enumerate(a):
        for v in bits(row):
            a[u]=row^(1<<v)
            s = (a[u] if row.bit_count()==4 else t[v]^(1<<u) if t[v].bit_count()==4
                 else next(s for s in ss if not s & ((1<<u)|(1<<v)) and
                           not reach(a,u,full^s) & (1<<v)))
            assert s.bit_count()<=3 and not s & ((1<<u)|(1<<v))
            assert not reach(a,u,full^s) & (1<<v)
            w.append((u,v,s))
            a[u]=row
    return len(ss),w

def run():
    start=time.monotonic()
    stats,best,near={}, {}, {}
    for trial in range(9000):
        for n in (15,16):
            for mode in range(3):
                rng=random.Random(632100001*n+1000000*mode+trial)
                a,prot=host(n,mode,rng)
                t=minimize(a,prot,rng,trial%4)
                low=sum(x.bit_count()==4 for x in a+t)
                key=n,mode
                ch,ds=stats.setdefault(key,(Counter(),Counter()))
                ch[low]+=1
                if key not in near or low<near[key][0]:
                    checks,w=certify(a)
                    near[key]=(low,trial,list(a),checks,len(w))
                if low>n:
                    continue
                d,R,M,U,V=repair(a,t)
                ds[d]+=1
                if key not in best or d<best[key][0]:
                    checks,w=certify(a)
                    best[key]=(d,trial,list(a),low,R,M,U,V,checks,len(w))
                if d==0:
                    perm=dict(M+[(i,i) for i in R])
                    D=[sum(1<<j for j in range(n) if i!=j and
                           (a[i]|(1<<i)) & (1<<perm[j])) for i in range(n)]
                    assert all(min(x.bit_count(),y.bit_count())>=4 and
                               max(x.bit_count(),y.bit_count())>4 for x,y in zip(D,transpose(D)))
                    print("COUNTEREXAMPLE",key,trial,a,perm,D,certify(D),flush=True)
                    return
        if time.monotonic()-start>235:
            break
    for key,(ch,ds) in stats.items():
        print(key,"seeds",sum(ch.values()),"lowest degree-5-copy count",min(ch),
              "attained",ch[min(ch)],"passing",sum(ds.values()),"deficiencies",sorted(ds.items()))
    print("best passing (d,trial,outmasks,low,R,M,U,V,checks,arcs)",best)
    print("lowest-copy seeds (low,trial,outmasks,checks,arcs)",near)
run()
```
