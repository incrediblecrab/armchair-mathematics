```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def mask(S):
    return sum(1 << v for v in S)

def graph(ms):
    A = [0]*len(ms)
    for v,m in enumerate(ms):
        assert 0 <= m < 1 << v
        A[v] |= m
        for u in bits(m):
            A[u] |= 1 << v
    return A

def cocomponents(A,s):
    while s:
        seen = front = s & -s
        while front:
            b = front & -front
            front ^= b
            new = s & ~seen & ~A[b.bit_length()-1]
            front |= new
            seen |= new
        yield seen
        s ^= seen

def exact_game(A,k):
    n = len(A)
    V = (1<<n)-1
    adj = [a|1<<v for v,a in enumerate(A)]
    Cs = list(combinations_with_replacement(range(n),k))
    ids = {c:i for i,c in enumerate(Cs)}
    nb = [list(bits(a)) for a in adj]
    T = []
    for C in Cs:
        t = V
        for c in C:
            t &= ~adj[c]
        T.append(t)
    D = [[*{ids[tuple(sorted(d))] for d in product(*(nb[c] for c in C))}] for C in Cs]
    @lru_cache(None)
    def reach(m):
        if not m: return 0
        b = m & -m
        return adj[b.bit_length()-1] | reach(m^b)
    trace = []
    while True:
        trace.append((sum(t.bit_count() for t in T),sum(bool(t) for t in T)))
        R = [reach(t) for t in T]
        U = []
        for t,ds in zip(T,D):
            for d in ds:
                t &= R[d]
                if not t: break
            U.append(t)
        if T==U: return len(Cs),trace
        T = U

def path_count(A):
    def rec(v,av,k):
        q = av & A[v]
        if k==1: return q.bit_count()
        return sum(rec(j,av&~A[v],k-1) for j in bits(q))
    return sum(rec(v,((1<<len(A))-1)^(1<<v),5) for v in range(len(A)))//2

ms = [0,1,1,1,1,17,2,4,8,16,32,12,2296,4100,2420,16392,31402,
      69636,228506,331780,318246,1064968,3267862,5259272]
A = graph(ms)
def first_dominator(A,biclique):
    for k in range(1,7):
        for vs in combinations(range(len(A)),k):
            s = covered = mask(vs)
            for v in vs: covered |= A[v]
            if covered.bit_count()==len(A) and (
                not biclique or len(list(cocomponents(A,s)))>=2):
                return vs
print("explicit joint-switch example: n,m,P6 =",len(A),sum(m.bit_count() for m in ms),path_count(A))
print("minimum dominating set / minimum dominating biclique:",first_dominator(A,False),
      first_dominator(A,True))
for k in (1,2,3):
    print("unrestricted",k,"(openings, [(states,nonempty openings)])",exact_game(A,k),flush=True)

# Seek short, independently replayable contradictions for the w=0 seeds.
# Use only a single pass of certificates involving one fresh vertex x:
# s+x dominates all names; if it is forbidden to dominate, it needs a
# P6-compatible nonneighbor y missing s. Ignore higher-order obligations.
E = list(combinations(range(1,6),2))
def star(h):
    ms = [0,1,1,1,1,1,2,4,8,16,32]
    for k,(i,j) in enumerate(E):
        if not (h>>k&1): ms[j] |= 1 << i
    return graph(ms)

def tri(i,j): return j*(j-1)//2+i
def shape(A,S):
    return sum(((A[S[i]]>>S[j])&1)<<tri(i,j) for i,j in combinations(range(len(S)),2))
P = {sum(1<<tri(*sorted((u,v))) for u,v in zip(p,p[1:])) for p in permutations(range(6))}
one,two = {},{}
for p in P:
    one.setdefault(p&1023,set()).add(p>>10)
    two.setdefault(p&63,{}).setdefault((p>>6)&15,set()).add(((p>>10)&15,p>>14))
def classes(Y,F,S):
    a = [F]
    for v in S:
        a = [m&~Y[v] for m in a]+[m&Y[v] for m in a]
    return a
def columns(X):
    return [sum(1<<k for k,x in enumerate(X) if x>>v&1) for v in range(11)]
def priv(x):
    q = x&63
    return q if not q&1 and q.bit_count()==1 else 0

def domains(A):
    X = [x for x in range(2048) if x&63 and all(
        not (x>>v&1 and priv(x) and priv(x)!=priv(A[v])) for v in range(6,11))]
    F = live = (1<<len(X))-1
    Y = columns(X)
    for S in combinations(range(11),5):
        no = one.get(shape(A,S))
        if no:
            cl = classes(Y,F,S)
            for v in no: live &= ~cl[v]
    X = [X[k] for k in bits(live)]
    Y = columns(X)
    F = (1<<len(X))-1
    R = [[F]*len(X) for _ in (0,1)]
    bypriv = {}
    for k,x in enumerate(X):
        bypriv[priv(x)] = bypriv.get(priv(x),0)|1<<k
    for k,x in enumerate(X):
        if priv(x): R[1][k] &= bypriv[0]|bypriv[priv(x)]
    for S in combinations(range(11),4):
        rules = two.get(shape(A,S))
        if not rules: continue
        cl = classes(Y,F,S)
        for u,ls in rules.items():
            if not cl[u]: continue
            z = [0,0]
            for v,e in ls: z[e] |= cl[v]
            if z[0] or z[1]:
                for k in bits(cl[u]):
                    R[0][k] &= ~z[0]
                    R[1][k] &= ~z[1]
    return X,Y,R,F

def short_certificate(h):
    A = star(h)
    X,Y,R,F = domains(A)
    V = (1<<11)-1
    adj = [a|(1<<v)|(Y[v]<<11) for v,a in enumerate(A)]
    adj += [x|((R[1][k]|1<<k)<<11) for k,x in enumerate(X)]
    C = (0,1,2)
    Ds = []
    for i,j in E:
        d = (0,i,j)
        if any(all(v==w or (A[v]>>w&1) for v,w in zip(C,p)) for p in permutations(d)):
            Ds.append(d)
    def safe(C):
        i,j,k = C
        return (V|(F<<11)) & ~(adj[i]|adj[j]|adj[k])
    roots = safe(C)
    tests = [(r,[adj[r]&safe(d) for d in Ds]) for r in bits(roots)]
    def survivors(elim):
        allowed = V|((F & ~elim)<<11)
        return [r for r,opts in tests if allowed>>r&1 and all(o&allowed for o in opts)]
    groups = []
    for size in range(1,5):
        for s in combinations(range(11),size):
            sm = cover = mask(s)
            miss = F
            for v in s:
                cover |= A[v]
                miss &= ~Y[v]
            xs = F
            for v in bits(V^cover):
                xs &= Y[v]
            if size>=3 and xs:
                ok = 0
                for co in cocomponents(A,sm):
                    q = xs
                    for v in bits(co): q &= Y[v]
                    ok |= q
                xs = ok
            elim = sum(1<<k for k in bits(xs) if not (miss & R[0][k]))
            if elim: groups.append((s,elim))
    combined = 0
    for s,b in groups: combined |= b
    before = len(survivors(0))
    after = survivors(combined)
    if after:
        return before,len(after),None,None
    # Delete redundant certificates, retaining smaller sets preferentially.
    groups.sort(key=lambda g:(-len(g[0]),g[1].bit_count(),g[0]))
    tail = [0]*(len(groups)+1)
    for i in reversed(range(len(groups))): tail[i] = tail[i+1]|groups[i][1]
    used = []
    kept = 0
    for i,(s,b) in enumerate(groups):
        if survivors(kept|tail[i+1]):
            kept |= b
            used.append(s)
    assert not survivors(kept)
    used.sort()
    desc = []
    for r,opts in tests:
        allowed = V|((F&~kept)<<11)
        if allowed>>r&1:
            d = next(d for d,o in zip(Ds,opts) if not (o&allowed))
            desc.append((r if r<11 else X[r-11],d[1:]))
    return before,0,used,desc

for h in [15,31,63,126,127,191,207,254,255,495,511,1023]:
    b,a,cert,actions = short_certificate(h)
    print(h,"winning robber roots before/after one structural pass:",b,a,
          "retained named subsets s:",cert,flush=True)
    if h in (15,1023) and actions is not None:
        print("  surviving initial name/type -> winning leaf pair:",actions)
```
