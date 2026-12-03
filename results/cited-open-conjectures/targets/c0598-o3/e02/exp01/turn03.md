```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def graph(H):
    g = nx.empty_graph(len(H))
    g.add_edges_from((i,j) for i,a in enumerate(H) for j in bits(a) if i<j)
    return g

def code(H):
    return nx.to_graph6_bytes(graph(H),header=False).strip().decode()

def extend(H,S):
    n = len(H)
    return tuple(a | (((S>>i)&1)<<n) for i,a in enumerate(H)) + (S,)

def paths(H):
    L = [[] for _ in range(7)]
    def walk(v,a,w,blocked,k):
        closed = blocked | H[v] | (1<<v)
        L[k].append((a,w^a,w,closed))
        if k<6:
            for t in bits(H[v] & ~blocked):
                walk(t,a,w|(1<<t),closed,k+1)
    for i in range(len(H)):
        walk(i,1<<i,1<<i,0,1)
    return L

def models(H):
    # Bit number S in a truth table represents the labeled trace S.
    n = len(H)
    N = 1<<n
    allrows = (1<<N)-1
    yes = [(allrows//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]
    no = [allrows^z for z in yes]
    L = paths(H)
    assert not L[6]
    def allowed(rules):
        ans = allrows ^ 1
        for inc,exc in rules:
            rows = allrows
            for i in bits(inc):
                rows &= yes[i]
            for i in bits(exc):
                rows &= no[i]
            ans &= ~rows
        return ans
    root = allowed({(a,b) for a,b,_,_ in L[4]})
    bad6 = {(a,b) for a,b,_,_ in L[5]}
    for i,j in [(1,4),(2,3)]:
        for a,b,_,closed in L[i]:
            for c,d,w,_ in L[j]:
                if not closed & w:
                    bad6.add((a|c,b|d))
    return root,allowed(bad6)

def game(H,k,nr):
    n = len(H)
    full = (1<<nr)-1
    cl = [a|(1<<i) for i,a in enumerate(H)]
    lists = [list(bits(a)) for a in cl]
    D = max(map(len,lists))
    nb = np.array([a+[a[0]]*(D-len(a)) for a in lists],dtype=np.intp)
    tabs = []
    for h in range(0,nr,8):
        tab = [0]*256
        for z in range(1,256):
            b=z&-z
            i=h+b.bit_length()-1
            tab[z]=tab[z^b] | (cl[i]&full if i<nr else 0)
        tabs.append(np.asarray(tab,dtype=np.uint32))
    safe = np.full((n,)*k,full,dtype=np.uint32)
    for i in range(k):
        dims = [1]*k
        dims[i]=n
        safe &= ~np.asarray(cl,dtype=np.uint32).reshape(dims)
    E = safe.copy()
    rounds = 0
    while True:
        reply = np.zeros_like(E)
        for h,tab in enumerate(tabs):
            reply |= tab[(E>>(8*h))&255]
        for j in range(k):
            reply = np.bitwise_and.reduce(np.take(reply,nb,axis=j),axis=j+1)
        new = safe & reply
        if np.array_equal(new,E):
            assert not E.any() or np.all(E)
            return sum(int(z).bit_count() for z in E.flat),rounds
        E = new
        rounds += 1

def dominates(H,k):
    cl = [a|(1<<i) for i,a in enumerate(H)]
    full = (1<<len(H))-1
    if k==2:
        return any(a|b==full for a,b in combinations(cl,2))
    return any(a|b|c==full for a,b,c in combinations(cl,3))

def orbit(S,perms,n):
    U=(1<<n)-1
    T = S if S.bit_count()<=n//2 else U^S
    flip=S^T
    I=list(bits(T))
    return {flip ^ sum(p[i] for i in I) for p in perms}

def isrigid(H):
    g=graph(H)
    it=nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()
    next(it)
    return next(it,None) is None

seeds = [
    'I?LRCecq?', 'Or`HOm@OhHBBEGHCgPSAJ', 'NWdPWEDQP`eGQH`D?PW',
    'M`hWGUQWZCQHAI@D_', 'MDWWKTQGXCIHaI@D_', 'LIkGhJBp@CaIAJ',
    'KrCiSMGPHDAJ', 'MD[WKTQGXCIHaI@D_', 'LI{GhJBp@CaIAJ',
    'KvCiSMGPHDAJ', 'K~CiSMGPHDAJ'
]
rigid_outputs = []
near = []
failures = []
totals = Counter()
for text in seeds:
    g=nx.from_graph6_bytes(text.encode())
    n=len(g)
    H=tuple(sum(1<<j for j in g[i]) for i in range(n))
    assert game(H,2,n)[0] and not game(H,3,n)[0]
    perms=[tuple(1<<p[i] for i in range(n))
           for p in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    root,free6=models(H)
    tested = root | free6
    seen=set()
    rootcounts=Counter()
    childcounts=Counter()
    best=None
    for S in bits(tested):
        if S in seen:
            continue
        O=orbit(S,perms,n)
        seen.update(O)
        J=extend(H,S)
        ok6=(free6>>S)&1
        if (root>>S)&1:
            e,r=game(J,2,n)
            key=("P6-free" if ok6 else "has-P6","evades" if e else "caught")
            rootcounts[key,"orbits"]+=1
            rootcounts[key,"labeled"]+=len(O)
            if e:
                L=paths(J)
                assert not any(a==1<<n for a,_,_,_ in L[5])
                assert bool(L[6])!=bool(ok6)
                failures.append((text,S,code(J),len(L[6]),e))
        if not ok6:
            continue
        childcounts["P6-free extension orbits"]+=1
        if dominates(J,2) or not game(J,2,n+1)[0]:
            continue
        if not dominates(J,3) and game(J,3,n+1)[0]:
            print("RECHECK unrestricted candidate:",code(J),text,S,flush=True)
            continue
        childcounts["three-cop extension orbits"]+=1
        stabilizer=len(perms)//len(O)
        if best is None or stabilizer<best[0]:
            best=(stabilizer,code(J),text,S)
        if stabilizer==1 and isrigid(J):
            childcounts["rigid three-cop extension orbits"]+=1
            rigid_outputs.append((code(J),text,S))
    assert len(seen)==tested.bit_count()
    if best:
        near.append(best)
    totals.update(rootcounts)
    print(text,"|Aut|",len(perms),"root:",dict(rootcounts),
          "extensions:",dict(childcounts),flush=True)
print("root totals (base graph distinguished):",dict(totals))
print("rooted failures:",failures[:20],"total",len(failures))
print("rigid three-cop graph6, parent, trace:",rigid_outputs[:30],"total",len(rigid_outputs))
print("lowest point stabilizer offspring per seed:",near)
```
