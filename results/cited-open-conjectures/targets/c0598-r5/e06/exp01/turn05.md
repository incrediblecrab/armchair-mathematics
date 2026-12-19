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
    assert 0 <= m < 1 << len(g)
    return tuple(a | (((m>>v)&1)<<len(g)) for v,a in enumerate(g)) + (m,)

def key(g,s):
    return sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(cb(s,2)))

def lift(a,s):
    return sum(1<<s[i] for i in bits(a))

bad1 = defaultdict(set)
bad2 = defaultdict(lambda:defaultdict(set))
for p in permutations(range(6)):
    if p[0] > p[-1]:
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

class Game:
    def __init__(self,g):
        self.n = n = len(g)
        self.M = M = types(g)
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
        self.T0 = []
        for c in C:
            h = union(1<<v for v in c)
            self.T0.append(sum(1<<j for j,m in enumerate(cl+M) if not m&h))
    def solve(self,T):
        while True:
            pred = [union(self.adj[j] for j in bits(t)) for t in T]
            S = T.copy()
            for i,ds in enumerate(self.moves):
                for d in ds:
                    S[i] &= pred[d]
                    if not S[i]:
                        break
            if S == T:
                return T
            T = S

cycle = tuple(1<<((v+1)%6) | 1<<((v-1)%6) for v in range(6))
A,B = (0,2,4),(1,3,5)
for x,y in [(10,5),(10,21),(42,5),(42,21)]:
    G = Game(add(add(cycle,x),y|64))
    T = G.solve(G.T0)
    print("seed",x,y,"A,x and B,y",bool(T[G.ix[A]]&64),bool(T[G.ix[B]]&128),
          "fixed states",sum(t.bit_count() for t in T),flush=True)

base = add(add(cycle,42),21|64)
R = Game(base)
T = R.solve(R.T0)
assert len(R.M)==168 and sum(t.bit_count() for t in T)==2728
idx = {m:8+j for j,m in enumerate(R.M)}
targets = [(R.ix[A],6),(R.ix[B],7)]
perms = [tuple((h+d*v)%6 for v in range(6)) + ((7,6) if h%2 else (6,7))
         for h in range(6) for d in (-1,1)]
pc = [[R.ix[tuple(sorted(p[v] for v in c))] for c in R.C] for p in perms]

# Track one actual outside vertex. Cop moves may use it while it is named.
# If the robber occupies a type, naming that very vertex cannot destroy
# a genuine evasion. Also, any type present must preserve BOTH seed targets
# for a completion realizing this forced opening and first reply.
start = monotonic()
children = []
seen = set()
for m in R.M:
    if m in seen:
        continue
    orbit = {}
    for k,p in enumerate(perms):
        orbit.setdefault(lift(m,p),k)
    seen.update(orbit)
    H = Game(add(base,m))
    proj = list(range(8))+[idx[m]]+[idx[q&255] for q in H.M]
    pre = [0]*len(R.adj)
    for j,z in enumerate(proj):
        pre[z] |= 1<<j
    embed = [H.ix[c] for c in R.C]
    children.append((m,orbit,H,pre,embed))
assert len(seen)==168
print("one-witness orbit count",len(children),"setup seconds",round(monotonic()-start,2),flush=True)

absent = 0
for rd in range(100):
    S = T.copy()
    newabsent = absent
    eliminated = []
    for m,orbit,H,pre,embed in children:
        if absent & (1<<idx[m]):
            continue
        banned = union(pre[j] for j in bits(absent))
        V = [t&~banned for t in H.T0]
        for i,d in enumerate(embed):
            V[d] &= ~union(pre[j] for j in bits(R.T0[i]&~T[i]))
        V = H.solve(V)
        if any(not (V[embed[i]]>>j&1) for i,j in targets):
            newabsent |= union(1<<idx[q] for q in orbit)
            eliminated.append((m,len(orbit)))
            continue
        for i,d in enumerate(embed):
            if V[d]&256:
                continue
            for q,k in orbit.items():
                S[pc[k][i]] &= ~(1<<idx[q])
    S = R.solve([s&~newabsent for s in S])
    print("round",rd+1,"impossible type orbits",eliminated,
          "absent types",newabsent.bit_count(),"states",sum(t.bit_count() for t in S),
          "targets",*[bool(S[i]&(1<<j)) for i,j in targets],
          "seconds",round(monotonic()-start,2),flush=True)
    done = (S==T and newabsent==absent) or any(not S[i]&(1<<j) for i,j in targets)
    T,absent = S,newabsent
    if done:
        break
for i,r in targets:
    replies = []
    for d in R.moves[i]:
        opts = R.adj[r]&T[d]
        if not opts&255:
            replies.append((opts.bit_count(),R.C[d],tuple(R.M[j] for j in bits(opts>>8))))
    print("target",R.C[i],r,"fewest outside replies",sorted(replies)[:4],flush=True)
```
