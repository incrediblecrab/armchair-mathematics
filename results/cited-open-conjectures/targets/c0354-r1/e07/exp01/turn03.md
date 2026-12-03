```python
from math import comb
from functools import lru_cache
from collections import deque
from time import monotonic

P = 2470802868028531

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def experiment(ell, rr, budget):
    start = monotonic()
    Z = 1 << (ell + rr)
    lm, rm = (1 << ell)-1, (1 << rr)-1
    d = max(ell,rr)//2
    # Trace arms, nearest the split first: left zeros, right ones.
    # u=x-21, v=10-y. At cut 30 the two excesses above 12 are
    # u+u' and v+v'. Moving the cut adds the same amount to both.
    def arms(z):
        return z & lm, z >> ell

    def self_extra(z):
        return max(2*(e & ((1<<k)-1)).bit_count()-k
                   for e,m in zip(arms(z),(ell,rr)) for k in range(m+1))

    def arm_cap(e,mask,t):
        # D<t iff the other arm's prefix heights are bounded by
        # k-h_k(e)+t-1. This is the unique greatest such arm.
        f = mask ^ e
        for _ in range(t-1):
            b = e & -e
            f |= b
            e ^= b
        return f

    def cap(z,t):
        l,r = arms(z)
        return arm_cap(l,lm,t) | (arm_cap(r,rm,t)<<ell)

    def covers(z):
        for e,m,off in zip(arms(z),(ell,rr),(0,ell)):
            for j in range(m-1):
                if (e>>j)&3 == 1:
                    yield z ^ (3<<(off+j))
            if (e>>(m-1))&1:
                yield z ^ (1<<(off+m-1))

    lower = [tuple(covers(z)) for z in range(Z)]
    @lru_cache(None)
    def down(z):
        h = 1<<z
        for j in lower[z]:
            h |= down(j)
        return h

    og = [(u,v) for u in range(-d,d+1) for v in range(-d,d+1) if min(u,v)<0]
    pg = [(u,v) for u in range(d+1) for v in range(d+1)]
    pn = {g:i*Z for i,g in enumerate(pg)}
    w, pw = {}, [0]*(Z*len(pg))
    for z in range(Z):
        l,r = arms(z)
        X,Y = {},{}
        for a in range(31-ell):
            u = min(d,a+ell-l.bit_count()-21)
            X[u] = X.get(u,0)+comb(30-ell,a)
        for b in range(33-rr):
            v = min(d,10-b-r.bit_count())
            Y[v] = Y.get(v,0)+comb(32-rr,b)
        for u,v in pg:
            pw[pn[u,v]+z] = X.get(u,0)*Y.get(v,0)
        E = self_extra(z)
        for j,(u,v) in enumerate(og):
            val = X.get(u,0)*Y.get(v,0)
            if val and E >= -2*min(u,v):
                w[j*Z+z] = val
    assert sum(pw)==P
    A0 = sum(1<<i for i in w)
    inf = sum(w.values())+1
    print("core",ell,rr,"all ranks; maximum possible quota miss",d,
          "saturated outsider types",len(w),"weight",inf-1,flush=True)

    # Encode incompatibility exactly as unions of dominance ideals.
    B, forced = {},{}
    for i in w:
        u,v = og[i//Z]
        z = i%Z
        f = 0
        for j,(a,b) in enumerate(og):
            t = -min(u+a,v+b)
            if t>0:
                f |= down(cap(z,t)) << (j*Z)
        B[i] = f & A0
        assert not ((B[i]>>i)&1)
        adj = set()
        for a in range(-u):
            adj.add(pn[a,d]+cap(z,-u-a))
        for b in range(-v):
            adj.add(pn[d,b]+cap(z,-v-b))
        forced[i] = tuple(adj)

    # Product deletions form downsets also in the two product slacks.
    # The DAG represents all failure edges, without materializing them.
    static = []
    for u,v in pg:
        off = pn[u,v]
        for z in range(Z):
            i = off+z
            static.extend((i,off+j) for j in lower[z])
            if u:
                static.append((i,pn[u-1,v]+z))
            if v:
                static.append((i,pn[u,v-1]+z))

    def flowbound(A):
        active = list(bits(A))
        m = len(pw)
        src = m+len(active)
        dst = src+1
        adj = [[] for _ in range(dst+1)]
        to, res = [],[]
        def edge(i,j,c):
            h = len(to)
            adj[i].append(h)
            adj[j].append(h+1)
            to.extend((j,i))
            res.extend((c,0))
        for i,j in static:
            edge(i,j,inf)
        for j,c in enumerate(pw):
            if c:
                edge(j,dst,c)
        total = 0
        for j,i in enumerate(active,m):
            edge(src,j,w[i])
            total += w[i]
            for k in forced[i]:
                edge(j,k,inf)
        while True:
            level = [-1]*len(adj)
            level[src] = 0
            q = deque([src])
            while q:
                i = q.popleft()
                if level[dst]>=0 and level[i]>=level[dst]:
                    continue
                for e in adj[i]:
                    j = to[e]
                    if res[e] and level[j]<0:
                        level[j] = level[i]+1
                        q.append(j)
            if level[dst]<0:
                return total,sum(1<<i for j,i in enumerate(active,m) if level[j]>=0)
            cur = [0]*len(adj)
            def send(i,c):
                if i==dst:
                    return c
                while cur[i]<len(adj[i]):
                    e = adj[i][cur[i]]
                    j = to[e]
                    if res[e] and level[j]==level[i]+1:
                        h = send(j,min(c,res[e]))
                        if h:
                            res[e] -= h
                            res[e^1] += h
                            return h
                    cur[i] += 1
                return 0
            while (h := send(src,inf)):
                total -= h

    def split(A,S):
        piv = sorted(((B[i]&S).bit_count(),i) for i in bits(S) if B[i]&S)
        if not piv:
            return None
        heads = list(dict.fromkeys(B[i]&S for _,i in reversed(piv)))
        heads = list(dict.fromkeys(heads[:10]+heads[::max(1,len(heads)//12)][:12]))
        guesses = set(heads)
        guesses.update(a&b for j,a in enumerate(heads) for b in heads[:j] if a&b)
        def common(T):
            b = A
            for i in bits(T):
                b &= B[i]
            return b
        best = (0,0,0)
        sides = None
        for y in sorted(guesses):
            x = common(y)
            if not x&S:
                continue
            y = common(x)
            h,k = (x&S).bit_count(),(y&S).bit_count()
            key = min(h,k),h*k,min(x.bit_count(),y.bit_count())
            if key>best:
                best,sides = key,(x,y)
        assert sides
        return sides

    stack,closed = [A0],[]
    calls = leaves = branches = reused = 0
    while stack and monotonic()-start<budget:
        A = stack.pop()
        if any(not (A & ~T) for T in closed):
            reused += 1
            continue
        ub,S = flowbound(A)
        calls += 1
        if calls==1:
            print("root net upper bound",ub,"min-cut outsider types",S.bit_count(),flush=True)
        if ub==0:
            leaves += 1
            closed.append(A)
            continue
        side = split(A,S)
        if side is None:
            gain = sum(w[i] for i in bits(S))
            print("POSITIVE compatible types; add/delete/size",gain,gain-ub,P+ub,
                  "groups",og,"selected types bitset",hex(S),flush=True)
            return
        if calls==1:
            print("first conflict biclique sizes",*[x.bit_count() for x in side],flush=True)
        branches += 1
        stack.extend(A & ~x for x in side)
    print("certified maximum net 0" if not stack else "unfinished",
          "flows",calls,"splits",branches,"zero-bound leaves",leaves,
          "reused",reused,"pending",len(stack),"seconds",round(monotonic()-start,2),flush=True)
    down.cache_clear()

experiment(4,4,70)
experiment(5,5,170)
```
