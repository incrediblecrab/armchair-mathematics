```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from pysat.solvers import Solver
from time import monotonic

# A uniform connector test: forget the identity of the current connector.
# If every neighbor outside N[0] of EVERY false clone of 0 on the Clebsch
# base is another such clone, paths of any length cannot reach a rim
# outside N[1]. Repeat with the optional fixed triangle vertex 17;
# its edge to the current clone is then unknown and both signs are tested.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def pats(k):
    tab = {}
    for p in permutations(range(6)):
        A = [0]*6
        for i,j in zip(p,p[1:]):
            A[i] |= 1<<j
            A[j] |= 1<<i
        key = sum((A[i]>>j&1)<<l for l,(i,j) in enumerate(combinations(range(k),2)))
        ms = tuple(A[i] & ((1<<k)-1) for i in range(k,6))
        if k==4:
            ms += (A[4]>>5&1,)
        tab.setdefault(key,set()).add(ms)
    return tab
one,two = pats(5),pats(4)
def key(G,sub):
    return sum((G[i]>>j&1)<<l for l,(i,j) in enumerate(combinations(sub,2)))
def add(G,t):
    return tuple(g|((t>>j&1)<<len(G)) for j,g in enumerate(G))+(t,)
def columns(T,n):
    return [sum(1<<i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
def groups(sub,on,A):
    g = [A]
    for j in sub:
        g = [u & ~on[j] for u in g]+[u & on[j] for u in g]
    return g
def roottypes(G):
    n = len(G)
    clauses = [[1,2,3,4],[n,-n]]
    for sub in combinations(range(n),5):
        for (m,) in one.get(key(G,sub),()):
            clauses.append([-(j+1) if m>>i&1 else j+1 for i,j in enumerate(sub)])
    ans = []
    with Solver(name='g3', bootstrap_with=clauses) as so:
        while so.solve():
            m = so.get_model()[:n]
            ans.append(sum(1<<(j-1) for j in m if j>0))
            so.add_clause([-j for j in m])
    return sorted(ans)

@lru_cache(None)
def pawmasks(ds):
    return [m for m in range(8) if
            sorted([d+(m>>l&1) for l,d in enumerate(ds)]+[m.bit_count()])==[1,2,2,3]]

def peel(G,T):
    n = len(G)
    old = (1<<n)-1
    N = [g|1<<j for j,g in enumerate(G)]
    allT = (1<<len(T))-1
    on = columns(T,n)
    E,Z = [allT]*len(T),[allT]*len(T)
    for sub in combinations(range(n),4):
        forb = two.get(key(G,sub))
        if forb:
            g = groups(sub,on,allT)
            for u,w,e in forb:
                if g[w]:
                    rel,allow = (E if e else Z), ~g[w]
                    for i in bits(g[u]):
                        rel[i] &= allow
    @lru_cache(None)
    def anti(h):
        if not h:
            return old,allT
        b = h & -h
        j = b.bit_length()-1
        a,c = anti(h^b)
        return a & ~N[j], c & ~on[j]
    promoted,marked = set(),[]
    for k in (2,3,4,5,6):
        for sub in combinations(range(n),k):
            h = sum(1<<j for j in sub)
            ds = tuple((G[j]&h).bit_count() for j in sub)
            sd = sorted(ds)
            cyc6 = k==6 and sd==[2]*6 and not any(
                G[sub[0]] & G[j] & h for j in bits(G[sub[0]]&h))
            if k==3 or (k==4 and sd==[1,2,2,3]) or cyc6:
                ao,ax = anti(h)
                if not ao:
                    marked.append((h,ax))
            if k==2:
                trig = allT
            elif k==3 and pawmasks(ds):
                trig = 0
                g = groups(sub,on,allT)
                for m in pawmasks(ds):
                    trig |= g[m]
            elif k==5 and sd==[1,1,2,2,2]:
                ends = [i for i,d in zip(sub,ds) if d==1]
                if G[ends[0]]>>ends[1]&1:
                    continue
                trig = allT
                for j,d in zip(sub,ds):
                    trig &= on[j] if d==1 else ~on[j]
            else:
                continue
            if trig:
                ao,ax = anti(h)
                for j in bits(ao):
                    trig &= on[j]
                if trig:
                    promoted.add((trig,ax))
    pool = allT
    seq = [pool.bit_count()]
    while True:
        bad = 0
        for h,c in marked:
            A = c & pool
            if not A:
                return None,seq,tuple(bits(h))
            for i in bits(pool & ~bad):
                if not (E[i]|Z[i]|1<<i)&A:
                    bad |= 1<<i
        for trig,c in promoted:
            A = c & pool
            for i in bits(trig & pool & ~bad):
                if not Z[i]&A:
                    bad |= 1<<i
        if not bad:
            return (pool,E,Z),seq,None
        pool &= ~bad
        seq.append(pool.bit_count())

def image(t,p):
    return sum(1<<p[j] for j in bits(t))
D = (1,2,4,8,15)
b = sum(1<<d for d in D)
base = tuple(sum(1<<(j^d) for d in D) for j in range(16))
start = monotonic()
for flag in (None,0,1):
    G = add(base,b)
    if flag is not None:
        G = add(G,b|1|(flag<<16))
    n = len(G)
    T = roottypes(G)
    result,seq,reason = peel(G,T)
    assert result is not None
    pool,E,Z = result
    on = columns(T,n)
    cone = pool & on[16] & ~on[0]
    off = {T[i]:i for i in bits(cone) if T[i]&65535 != b}
    aut = []
    for low in permutations((1,2)):
        for high in permutations((4,8,15)):
            p = [0]
            for t in (low+high)[:4]:
                p += [i^t for i in p]
            p += list(range(16,n))
            assert all(image(g,p)==G[p[j]] for j,g in enumerate(G))
            aut.append(p)
    print('triangle-edge flag',flag,'root peel',seq,'outside-N[0] neighbor types',
          cone.bit_count(),'off-clone before promotion',len(off),flush=True)
    tested = set()
    left = []
    for t,i in off.items():
        if t in tested:
            continue
        orb = {image(t,p) for p in aut}
        assert orb <= off.keys()
        tested |= orb
        T1 = sorted([T[j] for j in bits(pool & Z[i])] +
                    [T[j]|(1<<n) for j in bits(pool & E[i])])
        child,q,reason = peel(add(G,t),T1)
        if child is not None:
            left.extend(orb)
        print('  first off-clone',t,'orbit size',len(orb),'peel',q,
              'unbreakable guard set',reason,flush=True)
    assert tested==set(off)
    print('possible transitions out of clone class',sorted(left),
          'uniform component closure',not left,'elapsed',round(monotonic()-start,1),flush=True)
    if flag is None and not left:
        break
```
