```python
from collections import Counter
from itertools import combinations

identity = bytes(range(256))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def mask(xs):
    return sum(1 << x for x in set(xs))

class Weyl:
    def __init__(self, rank, double):
        self.rank = rank
        A = [[2 if i == j else -int(abs(i-j) == 1) for j in range(rank)] for i in range(rank)]
        A[double+1][double] = -2
        simple = [tuple(int(i == j) for j in range(rank)) for i in range(rank)]
        def reflect(i, v):
            k = sum(a*b for a,b in zip(A[i],v))
            return tuple(c - (k if i == j else 0) for j,c in enumerate(v))
        roots = simple[:]
        seen = set(roots)
        for v in roots:
            for i in range(rank):
                b = reflect(i,v)
                if b not in seen:
                    seen.add(b)
                    roots.append(b)
        self.R = sorted(v for v in roots if min(v) >= 0)
        r = self.r = len(self.R)
        roots = self.R + [tuple(-c for c in v) for v in self.R]
        ri = {v:i for i,v in enumerate(roots)}
        self.sr = [ri[v] for v in simple]
        S = self.S = [bytes(ri[reflect(i,v)] for v in roots) + identity[2*r:] for i in range(rank)]
        T = self.T = [None]*r
        queue = self.sr[:]
        for a,s in zip(queue,S):
            T[a] = s
        for a in queue:
            for s in S:
                b = s[a] % r
                if T[b] is None:
                    T[b] = s.translate(T[a]).translate(s)
                    queue.append(b)
        assert all(t is not None for t in T)
        W, index, length, parent, inv = [identity], {identity:0}, [0], [None], [identity]
        for u,w in enumerate(W):
            for j,s in enumerate(S):
                v = s.translate(w)
                if v not in index:
                    index[v] = len(W)
                    W.append(v)
                    length.append(length[u]+1)
                    parent.append((u,j))
                    inv.append(inv[u].translate(s))
        self.W,self.index,self.L,self.parent,self.inv = W,index,length,parent,inv
        self.rs = [[index[s.translate(w)] for s in S] for w in W]
        self.D = [mask(j for j,v in enumerate(row) if length[v]<length[u]) for u,row in enumerate(self.rs)]
        self.act = [[index[w.translate(t)] for t in T] for w in W]
        self.nbr = [mask(row) for row in self.act]
        down = self.down = [1<<i for i in range(len(W))]
        up = self.up = down[:]
        for u,row in enumerate(self.act):
            for v in row:
                if length[v]+1 == length[u]:
                    down[u] |= down[v]
        for u in reversed(range(len(W))):
            for v in self.act[u]:
                if length[v] == length[u]+1:
                    up[u] |= up[v]
        assert all((n & k).bit_count() == l for n,k,l in zip(self.nbr,down,length))

    def word(self,u):
        s = ""
        while u:
            u,j = self.parent[u]
            s = str(j+1) + s
        return s or "e"

def negative_seeds(H):
    def det(a,b,c):
        return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
    seeds = []
    for j in range(3):
        tops = [u for u in range(len(H.W)) if H.D[u] >> j & 1]
        ideals = {0}
        for v in tops:
            ideals.update([I | H.down[v] for I in ideals])
        exchanges = []
        for u in tops:
            g = H.W[u][H.sr[j]] % H.r
            for a,y in enumerate(H.act[u]):
                if H.L[y] <= H.L[u] or H.D[y] >> j & 1:
                    continue
                P = [k for k in range(H.r) if not det(H.R[g],H.R[a],H.R[k])]
                def plen(h):
                    return sum(H.L[H.act[h][k]] < H.L[h] for k in P)
                z, = [H.act[u][k] for k in P if k != a and plen(H.act[u][k]) == plen(y)]
                exchanges.append((u,y,z))
        for I in sorted(ideals):
            maxim = tuple(v for v in bits(I) if H.up[v]&I == 1<<v)
            for u,y,z in exchanges:
                if not I >> y & 1:
                    continue
                d,dy,dz = [(I&H.nbr[v]).bit_count() for v in (u,y,z)]
                if dz >= dy or any(H.L[v] != d for v in maxim if H.up[u] >> v & 1):
                    continue
                excluded = tuple(v for v in range(len(H.W)) if H.down[v] & ~I == 1<<v)
                seeds.append((j,u,y,z,maxim,excluded))
                print("seed",len(seeds),"j",j+1,"maximal words",[H.word(v) for v in maxim],
                      "u,y,yprime",list(map(H.word,(u,y,z))),"degrees",(d,dy,dz))
    assert len(seeds) == 3
    return seeds

def bond(s,t):
    p = s.translate(t)
    v,n = p,1
    while v != identity:
        v = v.translate(p)
        n += 1
    return n

def targeted(name,rank,double,H,seeds):
    G = Weyl(rank,double)
    flatset = set()
    for i in range(rank-2):
        if i <= double and double+1 <= i+2:
            P = tuple(k for k,r in enumerate(G.R) if all(not c or i<=a<=i+2 for a,c in enumerate(r)))
            assert len(P) == 9
            flatset.add(P)
    flats = sorted(flatset)
    for P in flats:
        for s in G.S:
            Q = tuple(sorted(s[k] % G.r for k in P))
            if Q not in flatset:
                flatset.add(Q)
                flats.append(Q)
    allow = [mask(v for v,d in enumerate(G.D) if d&J == J) for J in range(1<<rank)]
    counts = [Counter() for seed in seeds]
    pos, pairs = {}, {}
    sample = None
    for P in flats:
        simple = [k for k in P if all(G.T[k][b]<G.r for b in P if b!=k)]
        order = {tuple(sorted(bond(G.T[k],G.T[b]) for b in simple if b!=k)): k for k in simple}
        ss = [order[t] for t in ((2,3),(3,4),(2,4))]
        emb = [identity]
        for p,j in H.parent[1:]:
            emb.append(G.T[ss[j]].translate(emb[p]))
        for x0,a0 in enumerate(G.W):
            if any(G.inv[x0][k] >= G.r for k in ss):
                continue
            right = {a0[k]: j for j,k in enumerate(G.sr)}
            X = [G.index[a0.translate(h)] for h in emb]
            for i,(k,u,old,new,maxim,excluded) in enumerate(seeds):
                if ss[k] not in right:
                    continue
                j = right[ss[k]]
                x,y,z = X[u],X[old],X[new]
                candidates = allow[1<<j]
                for h in maxim:
                    candidates &= G.up[X[h]]
                for h in excluded:
                    candidates &= ~G.up[X[h]]
                for w in bits(candidates):
                    c = counts[i]
                    c["exact slice"] += 1
                    K,l = G.down[w],G.L[w]
                    deg = lambda v: (G.nbr[v]&K).bit_count()
                    if deg(x) != l:
                        continue
                    c["neutral base"] += 1
                    qy,qz = deg(y)-l,deg(z)-l
                    c["old positive"] += int(qy>0)
                    c["ambient drop"] += int(qz<qy)
                    c["old positive -> neutral"] += int(qy>0 and qz==0)
                    if (w,x) not in pairs:
                        J = G.D[w]&G.D[x]
                        eligible = G.nbr[x]&G.up[x]&K&allow[J]
                        if w not in pos:
                            pos[w] = mask(v for v in bits(K) if deg(v)>l)
                        witness = pos[w]&G.up[x]
                        hits = eligible & pos[w]
                        pairs[w,x] = (eligible,witness,hits)
                    eligible,witness,hits = pairs[w,x]
                    if qy>0 and qz==0 and hits:
                        key = (bool(hits & mask(G.act[x][a] for a in G.sr)), hits.bit_count(),
                               -(G.D[w]&G.D[x]).bit_count(), l)
                        if sample is None or key < sample[0]:
                            sample = (key,(w,x,y,z,eligible))
    print(name,"order",len(G.W),"B3 flats",len(flats),"per-seed counts",[dict(c) for c in counts])
    bad = [(w,x) for (w,x),(_,wit,hits) in pairs.items() if wit and not hits]
    print("distinct neutral pairs",len(pairs),"decisive by number of positive eligible products",
          dict(sorted(Counter(hits.bit_count() for _,wit,hits in pairs.values() if wit).items())),
          "counterexamples",len(bad))
    def certify(w,x,eligible):
        l,K = G.L[w],G.down[w]
        print("w,x words",G.word(w),G.word(x),"lengths",l,G.L[x],
              "J",[j+1 for j in bits(G.D[x]&G.D[w])],"d(x)",(G.nbr[x]&K).bit_count(),
              "eligible (simple-root coefficients, product word, degree)",
              [(G.R[a],G.word(v),(G.nbr[v]&K).bit_count()) for a,v in enumerate(G.act[x]) if eligible>>v&1])
    if bad:
        w,x = min(bad,key=lambda p:(G.L[p[0]],G.L[p[1]]))
        eligible,wit,_ = pairs[w,x]
        h = next(bits(wit))
        certify(w,x,eligible)
        print("positive witness word and degree",G.word(h),(G.nbr[h]&G.down[w]).bit_count())
    elif sample:
        w,x,y,z,eligible = sample[1]
        certify(w,x,eligible)
        print("old and replacement (word,degree)",[(G.word(v),(G.nbr[v]&G.down[w]).bit_count()) for v in (y,z)])

H = Weyl(3,1)
seeds = negative_seeds(H)
for spec in (("B4",4,2),("F4",4,1),("B5",5,3)):
    targeted(*spec,H,seeds)
```
