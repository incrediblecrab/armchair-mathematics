```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import defaultdict
from functools import lru_cache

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
    return tuple(a | (((m>>i)&1)<<len(g)) for i,a in enumerate(g)) + (m,)

def signature(g,V):
    return sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(combinations(V,2)))

@lru_cache(None)
def lift(a,V):
    return sum(1<<V[i] for i in bits(a))

p6 = set()
bad1 = defaultdict(set)
bad2 = defaultdict(lambda:defaultdict(set))
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    g = [0]*6
    for v,w in zip(p,p[1:]):
        g[v] |= 1<<w
        g[w] |= 1<<v
    p6.add(signature(g,range(6)))
    bad1[signature(g,range(5))].add(g[5]&31)
    if g[5]&16:
        bad2[signature(g,range(4))][g[4]&15].add(g[5]&15)
assert len(p6)==360

A,B,D,E,F,H = (0,2,4),(1,3,5),(0,1,3),(0,1,2),(0,5,8),(0,2,8)
cycle = tuple(1<<((v+1)%6) | 1<<((v-1)%6) for v in range(6))
base = add(add(cycle,42),21|64)

class Check:
    def __init__(self,g,pairtest=True):
        self.n = n = len(g)
        assert not any(signature(g,s) in p6 for s in combinations(range(n),6))
        full = (1<<n)-1
        ok = bytearray([1])*(full+1)
        for V in combinations(range(n),5):
            forb = [lift(a,V) for a in bad1.get(signature(g,V),())]
            if not forb:
                continue
            free = full ^ lift(31,V)
            s = free
            while True:
                for a in forb:
                    ok[s|a] = 0
                if not s:
                    break
                s = (s-1)&free
        self.M = M = [m for m in range(1,full+1) if m&63 and ok[m]]
        rows = [(1<<len(M))-1]*len(M)
        if pairtest:
            for V in combinations(range(n),4):
                rules = bad2.get(signature(g,V))
                if not rules:
                    continue
                groups = defaultdict(int)
                for i,m in enumerate(M):
                    groups[m&lift(15,V)] |= 1<<i
                for a,bs in rules.items():
                    ban = union(groups[lift(b,V)] for b in bs)
                    for i in bits(groups[lift(a,V)]):
                        rows[i] &= ~ban
        closed = [a|(1<<i) for i,a in enumerate(g)]
        self.adj = adj = closed.copy()
        for i,m in enumerate(M):
            adj.append(m | (rows[i]<<n) | (1<<(n+i)))
            for v in bits(m):
                adj[v] |= 1<<(n+i)
        C = list(combinations_with_replacement(range(n),3))
        self.ix = ix = {c:i for i,c in enumerate(C)}
        self.moves = moves = []
        for c in C:
            moves.append({ix[tuple(sorted(d))] for d in product(*(bits(closed[v]) for v in c))})
        cover = [sum(1<<j for j,m in enumerate(closed+M) if m>>v&1) for v in range(n)]
        allj = (1<<len(adj))-1
        T = [allj & ~(cover[a]|cover[b]|cover[c]) for a,b,c in C]
        self.hist = hist = [T]
        while True:
            pre = [union(adj[j] for j in bits(t)) for t in T]
            S = T.copy()
            for i,ds in enumerate(moves):
                for d in ds:
                    S[i] &= pre[d]
            if S==T:
                break
            hist.append(S)
            T = S

    def deaths(self,Q):
        return [next((i for i,T in enumerate(self.hist) if not T[self.ix[c]]&(1<<r)),None) for c,r in Q]

    def split(self,Q,d,expected):
        n = self.n
        best = None
        for cq,r in Q:
            i,j = self.ix[cq],self.ix[d]
            if j not in self.moves[i]:
                continue
            for depth,T in enumerate(self.hist):
                opts = T[j]&self.adj[r]
                if opts&((1<<n)-1):
                    continue
                vals = tuple(self.M[k] for k in bits(opts>>n))
                if set(vals)<=set(expected):
                    item = (depth,(cq,r),vals)
                    if best is None or item<best:
                        best = item
                    break
        return best

fullreq = ((A,6),(B,7))
tree = {
    (): (D,(164,212,228,244)),
    (164,): (E,(488,)),
    (228,): (E,(424,488)),
    (228,424): (F,(598,726)),
    (228,488): (F,(598,726)),
    (244,): (H,(232,242,250))
}
for pairtest in (False,True):
    print("PAIR TEST",pairtest,"initial seed masks / deaths (A,x),(B,y), 0=safety test",flush=True)
    for x,y in [(10,5),(10,21),(42,5),(42,21)]:
        ck = Check(add(add(cycle,x),y|64),pairtest)
        print((x,y),ck.deaths(fullreq),flush=True)
    cert = [True]
    def walk(g,Q,path):
        ck = Check(g,pairtest)
        deaths = ck.deaths(Q)
        if path in tree:
            d,opts = tree[path]
            split = ck.split(Q,d,opts)
            print("node",path,"types",len(ck.M),"destination",d,"(depth,source,reply masks)",split,flush=True)
            cert[0] &= split is not None
            for m in opts:
                walk(add(g,m),Q+((d,len(g)),),path+(m,))
        else:
            print("leaf",path,"types",len(ck.M),"dead claims",
                  [(q,k) for q,k in zip(Q,deaths) if k is not None],flush=True)
            cert[0] &= any(k is not None for k in deaths)
    walk(base,fullreq,())
    print("full/full proof tree verified",cert[0],flush=True)
    if pairtest:
        assert cert[0]
```
