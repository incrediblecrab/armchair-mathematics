```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from time import monotonic
import networkx as nx

start = monotonic()
def clock():
    if monotonic() - start > 275:
        raise TimeoutError

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def graph(A):
    G = nx.empty_graph(len(A))
    G.add_edges_from((i,j) for i,x in enumerate(A) for j in bits(x) if i < j)
    return G

def oracle(A, weights=None):
    w = weights if weights is not None else (1,) * len(A)
    @lru_cache(None)
    def f(p):
        if not p:
            return 0
        z = p & -p
        i = z.bit_length()-1
        return max(f(p^z), w[i]+f((p^z)&~A[i]))
    return f

try:
    import pynauty
    def key(A):
        return pynauty.certificate(pynauty.Graph(len(A), adjacency_dict={
            i:list(bits(x)) for i,x in enumerate(A)}))
except ImportError:
    def key(A):
        N = [tuple(bits(x)) for x in A]
        def visit(c):
            while True:
                sig = [(c[i],tuple(sorted(c[j] for j in ns))) for i,ns in enumerate(N)]
                idx = {s:k for k,s in enumerate(sorted(set(sig)))}
                nc = tuple(idx[s] for s in sig)
                stable = len(idx)==len(set(c))
                c = nc
                if stable: break
            cells = [[] for _ in idx]
            for i,k in enumerate(c): cells[k].append(i)
            if len(cells)==len(A):
                return tuple(sum(1<<c[j] for j in N[C[0]]) for C in cells)
            C = min((C for C in cells if len(C)>1),key=len)
            return min(visit(c[:i]+(len(cells),)+c[i+1:]) for i in C)
        return visit(tuple(x.bit_count() for x in A))

lo = lambda n:(3*n+7)//8
small = {}
for G in nx.graph_atlas_g():
    if not len(G) or not nx.is_connected(G): continue
    deg = [d for _,d in G.degree()]
    if min(deg)>=3 or max(deg)>3 or any(nx.triangles(G).values()): continue
    if not nx.check_planarity(G)[0]: continue
    A = tuple(sum(1<<j for j in G[i]) for i in range(len(G)))
    small.setdefault((len(A),oracle(A)((1<<len(A))-1)),[]).append(A)

@lru_cache(None)
def parts(n,a,k,smin=1):
    if not n: return ((),) if not a else ()
    if not k or a<lo(n): return ()
    out = []
    for s in range(smin,n+1):
        if 0<n-s<s: continue
        for b in range(lo(s),min(s,a-lo(n-s))+1):
            tails = parts(n-s,a-b,k-1,s)
            if not tails: continue
            for H in conn(s,b):
                out.extend((H,)+t for t in tails if not t or len(t[0])!=s or H<=t[0])
    return tuple(out)

def generate(n,a,d):
    r = n-d-1
    full = (1<<r)-1
    seen = set()
    for b in range(max(lo(r),a-d),min(a-1,r)+1):
        for P in parts(r,b,2*d):
            clock()
            R,cm = [],[]
            for H in P:
                off = len(R)
                cm.append(((1<<len(H))-1)<<off)
                R.extend(x<<off for x in H)
            deg = [x.bit_count() for x in R]
            if sum(max(0,d-t) for t in deg)>2*d: continue
            need1 = sum(1<<i for i,t in enumerate(deg) if t<d)
            need2 = sum(1<<i for i,t in enumerate(deg) if t+1<d)
            cap2 = sum(1<<i for i,t in enumerate(deg) if t<2)
            ports = [i for i,t in enumerate(deg) if t<3]
            L = ([0] if d==1 else []) + [1<<i for i in ports]
            L.extend((1<<i)|(1<<j) for i,j in combinations(ports,2) if not R[i]&(1<<j))
            f = oracle(R)
            for links in combinations_with_replacement(L,d):
                x,y = links if d==2 else (links[0],0)
                one,two = x|y,x&y
                if need1&~one or need2&~two or two&~cap2: continue
                if any(not m&one for m in cm): continue
                if (max(1+b,2+f(full^one)) if d==2 else 1+b)!=a: continue
                D = [t+int(bool(one&(1<<i)))+int(bool(two&(1<<i))) for i,t in enumerate(deg)]
                leafdeg = tuple(1+z.bit_count() for z in links)
                score = sum(leafdeg)
                if any(D[i]==d and sum(D[j] for j in bits(R[i]))+
                       sum(ld for z,ld in zip(links,leafdeg) if z&(1<<i))<score
                       for i in range(r)): continue
                A = list(R)+[0]*(d+1)
                for j,z in enumerate(links,r):
                    A[j] = z|(1<<(n-1))
                    A[-1] |= 1<<j
                    for i in bits(z): A[i] |= 1<<j
                A = tuple(A)
                h = key(A)
                if h in seen: continue
                seen.add(h)
                if nx.check_planarity(graph(A))[0]: yield A
            f.cache_clear()

@lru_cache(None)
def conn(n,a):
    if n<=7: return tuple(small.get((n,a),()))
    return tuple(A for d in (1,2) for A in generate(n,a,d))

def minimal(ms):
    out = []
    for x in sorted(set(ms),key=lambda u:(u.bit_count(),u)):
        if not any(z&x==z for z in out): out.append(x)
    return tuple(out)

def screen(A):
    n = len(A)
    full = (1<<n)-1
    deficit = tuple(3-x.bit_count() for x in A)
    ports = sum(1<<i for i,c in enumerate(deficit) if c)
    cap2 = sum(1<<i for i,c in enumerate(deficit) if c==2)
    closed = tuple(x|(1<<i) for i,x in enumerate(A))
    # Every core maximum set I must block a leaf of each claw, else
    # I + three leaves + two opposite centers has size 13. If I meets
    # D=S intersect core, I must block TWO leaves of EACH claw: two
    # free leaves + the opposite centers give a prohibited 12-set.
    g = oracle(A,tuple(64-c for c in deficit))
    v = g(full)
    assert 8*64-16 <= v <= 8*64
    if v>8*64-3:
        g.cache_clear()
        return "total capacity",()
    eligible = [i for i,c in enumerate(deficit) if not c and
                64+g(full&~closed[i])<=8*64-6]
    g.cache_clear()

    f = oracle(A)
    proj = set()
    def maximum(p,I,k):
        if not k:
            proj.add(I&ports)
            return
        if f(p)<k: return
        z = p&-p
        maximum(p^z,I,k)
        maximum((p^z)&~A[z.bit_length()-1],I|z,k-1)
    maximum(full,0,8)
    base = (0,)
    for m in minimal(proj):
        base = minimal(y for x in base for y in
                       ((x,) if x&m else (x|(1<<i) for i in bits(m) if x.bit_count()<6)))
        if not base: break

    G = graph(A)
    @lru_cache(None)
    def planar(us):
        H = G.copy()
        for j,u in enumerate(us,n): H.add_edges_from((j,i) for i in bits(u))
        return nx.check_planarity(H)[0]
    base = tuple(u for u in base if planar((u,)))
    @lru_cache(None)
    def packed(m,marked,ordinary,joint):
        F = (marked,)*m+(ordinary,)*(3-m)
        def dfs(r,one,two,chosen):
            if r==3: return not joint or planar(tuple(sorted(chosen)))
            for u in F[r]:
                if r and F[r]==F[r-1] and u<chosen[-1]: continue
                if u&one&~cap2 or u&two: continue
                t = chosen+(u,)
                if joint and r==1 and not planar(tuple(sorted(t))): continue
                if dfs(r+1,one|u,two|(one&u),t): return True
            return False
        return dfs(0,0,0,())
    if not packed(0,(),base,False):
        f.cache_clear()
        return "three blockers",()

    # Each actual union has <=6 vertices and contains a cofacial base
    # blocker. Iterate precisely those supersets, not all subsets of V.
    us = set()
    for h in base:
        for k in range(7-h.bit_count()):
            for p in combinations(bits(ports^h),k):
                us.add(h|sum(1<<i for i in p))
    doubles,records = [],[]
    for u in sorted(us,key=lambda u:(u.bit_count(),u)):
        if any(z&u==z for z in doubles): continue
        rem = full^u
        a = f(rem)
        assert a<=7
        if a<7:
            if planar((u,)): doubles.append(u)
        elif eligible:
            safe = sum(1<<i for i in eligible if f(rem&~closed[i])<=5)
            if safe: records.append((u,safe))
    f.cache_clear()
    doubles = tuple(doubles)
    keep = []
    for m in range(4):
        if m and not doubles: continue
        for ds in combinations(eligible,3-m):
            if any(closed[i]&closed[j] for i,j in combinations(ds,2)): continue
            D = sum(1<<i for i in ds)
            ordinary = (() if m==3 else tuple(u for u in
                        minimal(list(doubles)+[u for u,s in records if not D&~s])
                        if planar((u,))))
            if packed(m,doubles,ordinary,True): keep.append((m,D))
    return ("pass" if keep else "marked/unmarked unions"),keep

for d in (1,2):
    hist = Counter()
    choices = Counter()
    try:
        for A in generate(20,8,d):
            clock()
            stage,keep = screen(A)
            hist[stage] += 1
            if keep:
                choices.update(m for m,D in keep)
                print("KEEP",d,nx.to_graph6_bytes(graph(A),header=False).strip().decode(),
                      [(m,hex(D)) for m,D in keep],flush=True)
    except TimeoutError:
        print("PARTIAL connected minimum degree",d,"completed graphs",sum(hist.values()),
              dict(hist),"surviving choices",dict(choices),flush=True)
        break
    print("COMPLETE connected minimum degree",d,"core classes",sum(hist.values()),
          "first exclusion",dict(hist),"surviving choices by m",dict(choices),
          "elapsed",round(monotonic()-start,1),flush=True)
```
