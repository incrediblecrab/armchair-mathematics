```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b

def grow(A,s):
    return tuple(a | (((s >> i) & 1) << len(A)) for i,a in enumerate(A)) + (s,)

def components(A,s):
    while s:
        todo = s & -s
        part = 0
        while todo:
            b = todo & -todo
            todo -= b
            part |= b
            todo |= A[b.bit_length()-1] & s & ~part
        yield part
        s &= ~part

def good_rows(A,pendant=False):
    # A is already P6-free. Deleting the new vertex from an induced P6
    # leaves one or two path components on five vertices. It must see
    # precisely one endpoint of each. With its private pendant vertex
    # present, also reject attachment to just one endpoint of a P4.
    n = len(A)
    masks = np.arange(1<<n,dtype=np.int32)
    ok = np.ones(1<<n,dtype=bool)
    for k in ((4,5) if pendant else (5,)):
        for f in combinations(range(n),k):
            F = sum(1<<i for i in f)
            deg = [(A[i]&F).bit_count() for i in f]
            if max(deg)>2 or sum(deg) not in ((6,) if k==4 else (6,8)):
                continue
            comps = list(components(A,F))
            if len(comps) > (1 if k==4 else 2):
                continue
            ends = []
            for c in comps:
                e = [1<<i for i in bits(c) if (A[i]&c).bit_count()<=1]
                if not e:
                    break
                ends.append(e)
            else:
                projected = masks & F
                for choice in product(*ends):
                    ok[projected==sum(choice)] = False
    return ok

def two_escape(A,U):
    n = len(A)
    cl = [s|1<<i for i,s in enumerate(A)]
    safe = np.array([U & ~s for s in cl],dtype=np.int32)
    T = safe[:,None] & safe[None,:]
    if not T.all():
        return False
    moves = [list(bits(s)) for s in cl]
    width = max(map(len,moves))
    ix = np.array([m+[m[0]]*(width-len(m)) for m in moves],dtype=np.intp)
    tables = []
    for lo in range(0,U.bit_length(),4):
        lut = [0]*16
        for s in range(1,16):
            b = s&-s
            i = lo+b.bit_length()-1
            lut[s] = lut[s-b] | (cl[i]&U if i<n else 0)
        tables.append(np.array(lut,dtype=np.int32))
    while True:
        M = np.zeros_like(T)
        for k,tab in enumerate(tables):
            M |= tab[(T >> (4*k)) & 15]
        M = np.bitwise_and.reduce(M[ix],axis=1)
        M = np.bitwise_and.reduce(M.T[ix],axis=1).T
        W = T & M
        if not W.all():
            return False
        if np.array_equal(T,W):
            return True
        T = W

# Enumerate all twelve-vertex residuals containing an induced Petersen,
# allowing the first intermediate graph to be disconnected or two-cop-win.
pairs = list(combinations(range(5),2))
P = tuple(sum(1<<j for j,b in enumerate(pairs) if set(a).isdisjoint(b)) for a in pairs)
maps = []
for p in permutations(range(5)):
    im = [1<<pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs]
    m = [0]*1024
    for s in range(1,1024):
        b = s & -s
        m[s] = m[s-b] | im[b.bit_length()-1]
    maps.append(m)
mins = [min(m[s] for m in maps) for s in range(1024)]
first = good_rows(P)
stats = Counter()
reps = {}
for s in range(1024):
    if s!=mins[s] or not first[s]:
        continue
    stats["first_orbits"] += 1
    B = grow(P,s)
    allowed = good_rows(B)
    stabilizer = [m for m in maps if m[s]==s]
    for t in range(1024):
        if mins[t]<s or any(m[t]<t for m in stabilizer):
            continue
        if mins[t]==s and any(m[t]==s and m[s]<t for m in maps):
            continue
        for adj in (0,1):
            col = t | adj<<10
            if not allowed[col]:
                continue
            A = grow(B,col)
            if next(components(A,4095))!=4095 or max(map(int.bit_count,A))>10:
                continue
            stats["connected_P6free_decorated_orbits_degree_cap_10"] += 1
            if not two_escape(A,4095):
                continue
            stats["two_cop_evasion_decorated_orbits"] += 1
            key = tuple(sorted(a.bit_count() for a in A))
            g = nx.from_dict_of_lists({i:list(bits(a)) for i,a in enumerate(A)})
            bucket = reps.setdefault(key,[])
            if not any(nx.is_isomorphic(g,h) for _,h in bucket):
                bucket.append((A,g))
print("Delta=10 |R|=12, induced Petersen present:",dict(stats),flush=True)

ledger = Counter()
for bucket in reps.values():
    for A,g in bucket:
        allowed = good_rows(A,True)
        tested = 0
        live = []
        for s in map(int,np.flatnonzero(allowed)):
            if not s or s.bit_count()>=10 or any(A[i].bit_count()>=10 for i in bits(s)):
                continue
            tested += 1
            if two_escape(grow(A,s),4095):
                live.append(s)
        ledger[tested,len(live)] += 1
        if live:
            print("residual masks",A,"viable nonempty single-neighbor rows",live,flush=True)
print("distinct residuals",sum(ledger.values()),
      "(rows passing induced-path/degree, rows resisting two roamers) -> residual count",
      sorted(ledger.items()))
```
