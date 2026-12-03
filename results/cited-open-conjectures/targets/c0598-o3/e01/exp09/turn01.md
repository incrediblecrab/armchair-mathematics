```python
from collections import Counter
from functools import lru_cache

def experiment(n):
    V = 1 << n
    F = V - 1
    wt = [x.bit_count() for x in range(V)]
    layers = [sum(1 << x for x in range(V) if wt[x] == i) for i in range(n+1)]
    shell = [[0]*(n+1) for _ in range(V)]
    for x in range(V):
        for y in range(V):
            shell[x][wt[x^y]] |= 1 << y

    pairs = []
    for i in range(n+1):
        u = (1 << i)-1
        for j in range(n+1):
            for t in range(max(0,i+j-n), min(i,j)+1):
                v = ((1 << t)-1) | (((1 << (j-t))-1) << i)
                cells = [u&v, u&~v, v&~u, F&~(u|v)]
                reps = [0]
                for cell in cells:
                    opts = [0]
                    while cell:
                        bit = cell & -cell
                        opts.append(opts[-1] | bit)
                        cell ^= bit
                    reps = [z|p for z in reps for p in opts]
                pairs.append((i,j,t,u,v,sum(1 << z for z in reps)))

    stats = Counter()
    examples = {}
    for q in range(1 << (n-1)):
        E = 3 | (q << 2)  # closed-neighborhood distances
        ds = [d for d in range(n+1) if E >> d & 1]
        N = [sum(row[d] for d in ds) for row in shell]

        @lru_cache(None)
        def vertices(S):
            return sum(L for i,L in enumerate(layers) if S >> i & 1)

        @lru_cache(None)
        def fold(S):
            W = vertices(S)
            for i,j,t,u,v,_ in pairs:
                if i == j or not (S >> i & S >> j & 1):
                    continue
                A, B = N[u]&W, N[v]&W
                if A != B and not A & ~B:
                    S2, log = fold(S ^ (1 << i))
                    return S2, ((i,j,t),)+log
            return S, ()

        @lru_cache(None)
        def path6(S):
            W = vertices(S)
            for i,j,_,u,v,reps in pairs:
                if i>j or u==v or not (S >> i & S >> j & 1) or not (E >> wt[u^v] & 1):
                    continue
                # x-a-u-v-b-y, with x and y outside both closed neighborhoods.
                T = W & ~(N[u]|N[v])
                if T.bit_count() < 2:
                    continue
                A = W & N[u] & ~N[v] & reps
                B = W & N[v] & ~N[u]
                while A:
                    h = A & -A
                    A ^= h
                    a = h.bit_length()-1
                    X0 = T & N[a]
                    if not X0:
                        continue
                    bs = B & ~N[a]
                    while bs:
                        h = bs & -bs
                        bs ^= h
                        b = h.bit_length()-1
                        X = X0 & ~N[b]
                        Y = T & N[b] & ~N[a]
                        while X and Y:
                            h = X & -X
                            X ^= h
                            x = h.bit_length()-1
                            ys = Y & ~N[x]
                            if ys:
                                y = (ys & -ys).bit_length()-1
                                p = (x,a,u,v,b,y)
                                assert len(set(p)) == 6 and all(
                                    bool(E >> wt[p[l]^p[r]] & 1) == (r==l+1)
                                    for l in range(6) for r in range(l+1,6))
                                return p
            return ()

        @lru_cache(None)
        def dominate(S):
            W = vertices(S)
            ps = [(u,v) for i,j,_,u,v,_ in pairs if i<=j and (S >> i & S >> j & 1)]
            for u,v in ps:
                if u==v and not W & ~N[u]:
                    return (u,)
            for u,v in ps:
                if not W & ~(N[u]|N[v]):
                    return (u,v)
            for u,v in ps:
                R = W & ~(N[u]|N[v])
                Z = W
                while R and Z:
                    h = R & -R
                    R ^= h
                    Z &= N[h.bit_length()-1]
                if Z:
                    return (u,v,(Z & -Z).bit_length()-1)
            return ()

        for b in range(1,n+1):
            if max(ds)>2*b:
                continue
            for a in range(min(b-1,n-b)+1):  # identify complementary intervals
                S = (1 << (b+1)) - (1 << a)
                stats["parameters"] += 1
                core, log = fold(S)
                if not log:
                    continue
                stats["folded"] += 1
                if path6(core):
                    stats["core_has_P6"] += 1
                    continue
                dom = dominate(core)
                stats["core_free_dom_"+(str(len(dom)) if dom else ">3")] += 1
                p = path6(S)
                if p:
                    stats["last_P6_removed"] += 1
                    tag = "lost_P6_dom_"+str(len(dom))
                    ex = (a,b,ds[1:],log,[i for i in range(n+1) if core>>i&1],dom,p)
                    if tag not in examples or len(log) > len(examples[tag][3]):
                        examples[tag] = ex
    print(n, dict(stats), flush=True)
    for tag, ex in sorted(examples.items()):
        print(" ",tag,ex,flush=True)

for n in range(2,10):
    experiment(n)
```
