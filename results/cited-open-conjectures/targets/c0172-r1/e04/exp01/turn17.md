```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np

# Arbitrarily many interacting separating cycles, allowing each successive
# rim to have either four or five vertices. An independently marked final
# annulus can be nonproper; earlier annuli try all-rainbow colorings.
start = monotonic()
C = range(4)
widths = (4,5)
cap = tuple(15 if m.bit_count() >= 3 else m for m in range(16))
cp = np.array(cap,dtype=np.uint8)
pm = list(permutations(C))
cm = [tuple(sum(1<<p[c] for c in C if m>>c&1) for m in range(16)) for p in pm]
def bits(m):
    while m:
        b = m&-m
        yield b.bit_length()-1
        m ^= b
def proper(cs): return all(x!=y for x,y in zip(cs,cs[1:]+cs[:1]))
def dihedral(n): return [tuple((a+j*d)%n for j in range(n)) for a in range(n) for d in (1,-1)]
D = {n:dihedral(n) for n in widths}

@lru_cache(None)
def label(cs):
    vals = tuple(dict.fromkeys(cs))
    cc = tuple(vals.index(c) for c in cs)
    return cc,[j for j,p in enumerate(pm) if tuple(p[c] for c in cs)==cc]

@lru_cache(None)
def profile(cs,s):
    cc,js = label(cs)
    return cc,min(tuple(cm[j][m] for m in s) for j in js)

@lru_cache(None)
def variants(st):
    cs,s = st
    return tuple({tuple(cm[j][m] for m in s) for j in label(cs)[1]})

def annuli(p,q):
    unique = set()
    for ones in combinations(range(p+q),p):
        for off in range(q):
            i,j = 0,off
            F = []
            for t in range(p+q):
                if t in ones:
                    F.append((i,(i+1)%p,p+j))
                    i=(i+1)%p
                else:
                    F.append((i,p+j,p+(j+1)%q))
                    j=(j+1)%q
            top = p+q
            fs = F+[(top,v,(v+1)%p) for v in range(p)]+[
                (top+1,p+v,p+(v+1)%q) for v in range(q)]
            if len({tuple(sorted(f)) for f in fs})!=len(fs): continue
            E = Counter(tuple(sorted(e)) for f in fs for e in combinations(f,2))
            if any(z!=2 for z in E.values()): continue
            N = [set() for _ in range(top+2)]
            for a,b in E: N[a].add(b); N[b].add(a)
            if min(map(len,N))<4 or any(len(N[a]&N[b])!=2 for a,b in E): continue
            key = min(tuple(sorted(tuple(sorted(v if v<p else p+d[v-p] for v in f))
                             for f in F)) for d in D[q])
            unique.add(key)
    return sorted(unique)

geom = {(p,q):annuli(p,q) for p,q in product(widths,repeat=2)}
print("annuli up to outer relabeling",{k:len(v) for k,v in geom.items()},flush=True)
csset = {n:sorted({label(c)[0] for c in product(C,repeat=n) if proper(c)}) for n in widths}
outer = {n:np.array(list(product(C,repeat=n)),dtype=np.uint8) for n in widths}
wheel,states = {},{}
for n in widths:
    wheel[n] = set()
    for cs in csset[n]:
        for h in C:
            if h in cs or len(set(cs))<3: continue
            ms = tuple(cap[(1<<h)|(1<<cs[v-1])|(1<<cs[(v+1)%n])] for v in range(n))
            wheel[n].add(profile(cs,ms))
    states[n] = set(wheel[n])

mid, finals = {},{}
for (p,q),lst in geom.items():
    for g,F in enumerate(lst):
        N = [set() for _ in range(p+q)]
        for f in F:
            for a,b in combinations(f,2): N[a].add(b); N[b].add(a)
        key = (p,q,g)
        mid[key] = set()
        inc = tuple(sum(1<<j for j,f in enumerate(F) if v in f) for v in range(p+q))
        opts = {}
        for cs in csset[p]:
            cols = np.column_stack([np.full(len(outer[q]),a,dtype=np.uint8) for a in cs]+
                                   [outer[q][:,j] for j in range(q)])
            masks = 1<<cols
            new = np.column_stack([np.bitwise_or.reduce(masks[:,[u for u in N[v] if u>=p]],axis=1)
                                   for v in range(p)])
            seen = cp[np.column_stack([np.bitwise_or.reduce(masks[:,list(N[v])],axis=1)
                                       for v in range(p,p+q)])]
            R = np.zeros(len(cols),dtype=np.uint16)
            for i,(a,b,c) in enumerate(F):
                ok = (cols[:,a]!=cols[:,b]) & (cols[:,b]!=cols[:,c]) & (cols[:,c]!=cols[:,a])
                R |= ok.astype(np.uint16)<<i
            for i in np.flatnonzero(R==(1<<len(F))-1):
                st = profile(tuple(map(int,outer[q][i])),tuple(map(int,seen[i])))
                mid[key].add((cs,tuple(map(int,new[i])),st))
                states[q].add(st)
            bad = sum((seen[:,i]!=15).astype(np.uint16)<<(p+i) for i in range(q))
            opts[cs] = (new,bad,R)
        finals[key] = inc,opts

for n in widths:
    for cs,s in tuple(states[n]):
        for d in D[n]:
            states[n].add(profile(tuple(cs[i] for i in d),tuple(s[i] for i in d)))
states = {n:sorted(S) for n,S in states.items()}
ids = {n:{s:i for i,s in enumerate(S)} for n,S in states.items()}

@lru_cache(None)
def capable(p,cs,new):
    return sum(1<<i for i,st in enumerate(states[p]) if st[0]==cs and
               any(all(cap[a|b]==15 for a,b in zip(ms,new)) for ms in variants(st)))

trans = {}
for (p,q,g),rows in mid.items():
    T = {}
    for cs,new,st in rows: T[st] = T.get(st,0)|capable(p,cs,new)
    trans[p,q,g] = [(req,1<<ids[q][st]) for st,req in T.items() if req]

rot = {}
for n in widths:
    rot[n] = [tuple(1<<ids[n][profile(tuple(cs[i] for i in d),tuple(s[i] for i in d))]
                    for cs,s in states[n]) for d in D[n]]
@lru_cache(None)
def orbit(n,B):
    idx = tuple(bits(B))
    return tuple(sum(r[i] for i in idx) for r in rot[n])
def insert(pool,n,B,path):
    orb = orbit(n,B)
    b = min(orb)
    if any(v&b==v for a,_ in pool for v in orbit(n,a)): return
    pool[:] = [(a,h) for a,h in pool if not any(v&a==v for v in orb)]
    pool.append((b,path+(orb.index(b),)))

basis = {n:[(sum(1<<ids[n][st] for st in wheel[n]),(n,))] for n in widths}
expanded = set()
for rnd in range(60):
    todo = [(n,B,h) for n,rows in basis.items() for B,h in rows if (n,B) not in expanded]
    if not todo: break
    for p,B,h in todo:
        expanded.add((p,B))
        for q in widths:
            for g in range(len(geom[p,q])):
                b = sum(o for req,o in trans[p,q,g] if B&req)
                insert(basis[q],q,b,h+((p,q,g),))
        if monotonic()-start>175: break
    print("prefix round",rnd+1,"basis",tuple(len(basis[n]) for n in widths),
          "expanded",len(expanded),"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>175: break
complete = all((n,b) in expanded for n in widths for b,h in basis[n])
print("profile counts",{n:len(S) for n,S in states.items()},"closure",complete,
      "prefix gaps",[(n,h) for n in widths for b,h in basis[n] if not b],flush=True)

# For each concrete coloring admissible masks are exactly the submasks
# of R which hit the incident faces of every still-unsatisfied vertex.
@lru_cache(None)
def masksets(f):
    full = (1<<(1<<f))-1
    cols = [sum(1<<m for m in range(1<<f) if m>>j&1) for j in range(f)]
    sub = [full]*(1<<f)
    for r in range((1<<f)-2,-1,-1):
        bit = (~r & (r+1))
        sub[r] = sub[r|bit] & ~cols[bit.bit_length()-1]
    return full,sub

tests = instances = failures = 0
for (p,q,g),(inc,opts) in finals.items():
    f = p+q
    full,sub = masksets(f)
    hit = [full ^ sub[((1<<f)-1)^x] for x in inc]
    sat = [full]
    for v in range(f): sat += [a&hit[v] for a in sat]
    cache = {}
    def witnesses(i):
        if i in cache: return cache[i]
        st = states[p][i]
        new,bad,R = opts[st[0]]
        W = 0
        for ms in variants(st):
            missing = cp[new | np.asarray(ms,dtype=np.uint8)] != 15
            pat = bad.copy()
            for v in range(p): pat |= missing[:,v].astype(np.uint16)<<v
            if np.any((pat==0)&(R==(1<<f)-1)):
                W=full
                break
            for k in np.unique((R.astype(np.uint32)<<f)|pat):
                k=int(k)
                W |= sub[k>>f] & sat[k&((1<<f)-1)]
            if W==full: break
        cache[i]=W
        return W
    for B,h in basis[p]:
        W = 0
        for i in bits(B):
            W |= witnesses(i)
            if W==full: break
        tests += 1
        instances += 1<<f
        if W!=full:
            failures += 1
            if failures<=4:
                print("restricted strategy gap: prefix (strip,outer permutation), final strip, mask",
                      h,(p,q,g),next(bits(full^W)),flush=True)
    if monotonic()-start>267:
        print("budget; final table tests partial",flush=True)
        break
print("final table/annulus tests",tests,"of",
      sum(len(basis[p])*len(lst) for (p,q),lst in geom.items()),
      "table/annulus/mask tests",instances,"strategy gaps",failures,
      "seconds",round(monotonic()-start,2))
```
