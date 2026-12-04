```python
from itertools import combinations as cb, combinations_with_replacement as cwr, permutations, product
from collections import defaultdict, Counter
from time import monotonic

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def union(xs):
    a = 0
    for x in xs:
        a |= x
    return a

def add(g,m):
    assert 0 <= m < 1<<len(g)
    return tuple(a | (((m>>v)&1)<<len(g)) for v,a in enumerate(g)) + (m,)

def key(g,s):
    return sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(cb(s,2)))

def lift(a,s):
    return sum(1<<s[i] for i in bits(a))

bad1 = defaultdict(set)
bad2 = defaultdict(lambda:defaultdict(set))
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    g = [0]*6
    for v,w in zip(p,p[1:]):
        g[v] |= 1<<w
        g[w] |= 1<<v
    bad1[key(g,range(5))].add(g[5]&31)
    if g[5]&16:
        bad2[key(g,range(4))][g[4]&15].add(g[5]&15)

def types(g):
    full = (1<<len(g))-1
    ok = bytearray([1])*(full+1)
    for s in cb(range(len(g)),5):
        e = [lift(a,s) for a in bad1.get(key(g,s),())]
        if e:
            out = full ^ lift(31,s)
            z = out
            while True:
                for a in e:
                    ok[z|a] = 0
                if not z:
                    break
                z = (z-1)&out
    return [m for m in range(1,full+1) if m&63 and ok[m]]

def rel(g,M):
    rows = [(1<<len(M))-1]*len(M)
    for s in cb(range(len(g)),4):
        P = bad2.get(key(g,s))
        if not P:
            continue
        mask = lift(15,s)
        groups = defaultdict(int)
        for i,m in enumerate(M):
            groups[m&mask] |= 1<<i
        for a,B in P.items():
            f = union(groups.get(lift(b,s),0) for b in B)
            if f:
                for i in bits(groups.get(lift(a,s),0)):
                    rows[i] &= ~f
    return rows

A,B,D = (0,2,4),(1,3,5),(0,1,3)
class Game:
    def __init__(self,g):
        self.n = n = len(g)
        self.M = M = types(g)
        self.index = {m:n+i for i,m in enumerate(M)}
        cl = [m | (1<<v) for v,m in enumerate(g)]
        adj = cl.copy()
        for i,(m,e) in enumerate(zip(M,rel(g,M))):
            j = n+i
            adj.append(m | (e<<n) | (1<<j))
            for v in bits(m):
                adj[v] |= 1<<j
        self.adj = adj
        self.C = C = list(cwr(range(n),3))
        self.ix = ix = {c:i for i,c in enumerate(C)}
        self.moves = [sorted({ix[tuple(sorted(d))] for d in product(*(bits(cl[v]) for v in c))}) for c in C]
        cover = [sum(1<<j for j,m in enumerate(cl+M) if m>>v&1) for v in range(n)]
        allj = (1<<len(adj))-1
        self.init = [allj & ~(cover[a]|cover[b]|cover[c]) for a,b,c in C]
        # At *any* surviving parity state the robber must see the whole
        # opposite triple: shift, pin both robber endpoints, and apply the
        # rejected or target-losing eight-vertex seeds of the first census.
        for c,required in ((A,42),(B,21)):
            self.init[ix[c]] &= sum(1<<j for j,m in enumerate(list(g)+M) if m&63==required)
    def solve(self,T):
        while True:
            pred = [union(self.adj[j] for j in bits(t)) for t in T]
            S = T.copy()
            for i,ds in enumerate(self.moves):
                for d in ds:
                    S[i] &= pred[d]
                    if not S[i]:
                        break
            if S==T:
                return T
            T = S

def analyze(g,targets,limit):
    G = Game(g)
    n = G.n
    T = G.solve(G.init)
    targets = [(G.ix[c],r) for c,r in targets]
    def holds(t):
        return all(t[i]>>r&1 for i,r in targets)
    def challenges(T):
        out = set()
        for i,r in targets:
            for d in G.moves[i]:
                q = G.adj[r]&T[d]
                if not q&((1<<n)-1):
                    out.add((d,q))
        return sorted(out,key=lambda a:(a[1].bit_count(),a))
    def card(T):
        return sum(t.bit_count() for t in T)
    print("order",n,"outside types",len(G.M),"starting fixed states",card(T),
          "targets",holds(T),flush=True)
    if not holds(T):
        return
    children = {}
    absent = 0
    for rd in range(6):
        old = T
        ch = challenges(T)
        needed = union(q for d,q in ch)
        # Pin every type in a small mandatory disjunction. Other types need
        # not be pinned for a sound exclusion; this keeps the run bounded.
        picked = sorted(set(j for d,q in ch if q.bit_count()<=limit for j in bits(q)))
        if not picked:
            break
        for j in picked:
            if j in children:
                continue
            m = G.M[j-n]
            H = Game(add(g,m))
            mask = (1<<n)-1
            pj = list(range(n))+[j]+[G.index[t&mask] for t in H.M]
            pre = [0]*len(G.adj)
            for k,z in enumerate(pj):
                pre[z] |= 1<<k
            embed = [H.ix[c] for c in G.C]
            children[j] = (H,pj,pre,embed)
        S = T.copy()
        newabsent = absent
        proj = {}
        usable = {}
        for j,(H,pj,pre,embed) in children.items():
            if absent>>j&1:
                continue
            banned = union(pre[z] for z in bits(absent))
            V = [t&~banned for t in H.init]
            for i,d in enumerate(embed):
                V[d] &= ~union(pre[z] for z in bits(G.init[i]&~T[i]))
            V = H.solve(V)
            if any(not V[embed[i]]>>r&1 for i,r in targets):
                newabsent |= 1<<j
                continue
            usable[j] = [bool(V[d]&(1<<n)) for d in embed]
            # Every real winning state must lift in this pinned graph if
            # this type occurs. For a state with robber on the pinned
            # vertex itself, survival specifically at that vertex is needed.
            proj[j] = []
            for i,d in enumerate(embed):
                proj[j].append(union(1<<pj[k] for k in bits(V[d])))
                if not usable[j][i]:
                    S[i] &= ~(1<<j)
        for d,q in ch:
            q &= ~newabsent
            if any(j not in children for j in bits(q)):
                continue
            eligible = [j for j in bits(q) if j in usable and usable[j][d]]
            for i in range(len(S)):
                S[i] &= union(proj[j][i] for j in eligible)
        T = G.solve([s&~newabsent for s in S])
        print(" round",rd+1,"pinned",len(children),"absent",newabsent.bit_count(),
              "states",card(T),"targets",holds(T),
              "elapsed",round(monotonic()-start,1),flush=True)
        if not holds(T) or (T==old and newabsent==absent):
            break
        absent = newabsent
    if holds(T):
        print(" smallest forced outside replies",
              [(G.C[d],tuple(G.M[j-n] for j in bits(q))) for d,q in challenges(T)[:5]],flush=True)

cycle = tuple(1<<((v+1)%6) | 1<<((v-1)%6) for v in range(6))
base = add(add(cycle,42),21|64)
start = monotonic()
for m in (None,164,212,228,244):
    g = base if m is None else add(base,m)
    print("branch",m,flush=True)
    analyze(g,[(A,6),(B,7)]+([] if m is None else [(D,8)]),6 if m is None else 4)
```
