```python
from itertools import combinations
from collections import defaultdict, Counter
from time import monotonic
from pysat.solvers import Minisat22

words = [
    "065 076 017 167 126 236 346 486 458 568",
    "065 076 017 167 126 286 258 235 345 568",
    "065 076 017 167 136 123 386 358 345 568",
    "065 076 017 167 146 134 123 486 458 568",
    "065 076 017 187 128 278 237 347 457 567",
    "065 076 017 187 128 278 257 235 345 567",
    "065 076 017 187 138 123 378 357 345 567",
    "065 076 017 187 148 134 123 478 457 567",
]
def triples(w):
    return {tuple(sorted(map(int,t))) for t in w.split()}
mirror = [0,5,4,3,2,1,7,6,8]
for a,b in [(0,4),(1,7),(2,6),(3,5)]:
    assert {tuple(sorted(mirror[i] for i in t)) for t in triples(words[a])} == triples(words[b])

def disk(h):
    F = []
    for i in range(3):
        j = (i+1)%3
        M = [0,1+i,4+i,7+4*i,4+j,1+j,8+4*i,9+4*i,10+4*i]
        F.extend(tuple(M[int(x)] for x in t) for t in words[h].split())
    inc = defaultdict(list)
    for f,t in enumerate(F):
        for a,b in combinations(t,2):
            inc[tuple(sorted((a,b)))].append(f)
    E = sorted(inc)
    I = [tuple(j for j,e in enumerate(E,1) if v in e) for v in range(19)]
    D = [inc[e] if len(inc[e])==2 else inc[e]+[30] for e in E]
    assert len(E)==48 and len(F)==30 and sum(30 in d for d in D)==6
    return E,I,D,F

def rooted(s,arcs):
    while s.solve():
        m = set(s.get_model())
        par = {g:(f,k) for k,f,g in arcs if k in m}
        cuts = set()
        for start in par:
            seen,ks,u = {},[],start
            while u in par and u not in seen:
                seen[u] = len(ks)
                u,k = par[u]
                ks.append(k)
            if u in seen:
                cuts.add(tuple(sorted(ks[seen[u]:])))
        if not cuts:
            return m
        for C in cuts:
            s.add_clause([-k for k in C])
    return None

colors = range(4)
cp = tuple(combinations(colors,2))
def x(v,c): return 1+4*v+c

def coloring(N,keep):
    A = [[x(v,c)] for c,v in enumerate(keep)]
    for v,U in enumerate(N):
        A.append([x(v,c) for c in colors])
        A.extend([-x(v,a),-x(v,b)] for a,b in cp)
        if len(U) in (2,3):
            A.extend([-x(i,c),-x(j,c)] for i,j in combinations(U,2) for c in colors)
        elif len(U)>3:
            A.extend([x(i,c) for i in U for c in ab] for ab in cp)
    with Minisat22(bootstrap_with=A) as cs:
        if not cs.solve():
            return None
        M = set(cs.get_model())
    col = [next(c for c in colors if x(v,c) in M) for v in range(19)]
    assert all(len({col[u] for u in U})>=min(len(U),3) for U in N)
    return col

def rot(v):
    if v==0: return 0
    if v<=3: return 1+v%3
    if v<=6: return 4+(v-3)%3
    return 7+(v-7+4)%12
def reps(h):
    E,I,D,F = disk(h)
    targets = set()
    for v,J in enumerate(I):
        U = sorted(E[i-1][0]^E[i-1][1]^v for i in J)
        for k in combinations(U,3):
            if len(set(k)&{1,2,3}) >= (3 if h==0 else 2):
                targets.add((v,k))
    def r(t):
        v,k=t
        return rot(v),tuple(sorted(map(rot,k)))
    assert all(r(t) in targets for t in targets)
    return sorted(t for t in targets if t==min(t,r(t),r(r(t))))

def search(h,t,keep,budget):
    E,I,D,F = disk(h)
    ends = [{i:E[i-1][0]^E[i-1][1]^v for i in J} for v,J in enumerate(I)]
    fixed = {i:ends[t][i] not in keep for i in I[t]}
    A = [[i if d else -i] for i,d in fixed.items()]
    ins,outs = [[] for _ in range(31)],[[] for _ in range(31)]
    arcs = []
    for i,(u,v) in enumerate(D,1):
        a,b = 49+2*i,50+2*i
        A += [[-i,a,b],[-a,i],[-b,i],[-a,-b]]
        for k,f,g in ((a,u,v),(b,v,u)):
            outs[f].append(k); ins[g].append(k); arcs.append((k,f,g))
    A.extend([-k] for k in ins[30])
    for f in range(30):
        A.extend([-a,-b] for a,b in combinations(ins[f],2))
        A.extend([-k]+ins[f] for k in outs[f])
    cache = {}
    new = 150
    ncol = 0
    begin = monotonic()
    with Minisat22(bootstrap_with=A) as s:
        def gate(key):
            nonlocal new
            if key not in cache:
                new += 1
                cache[key] = new
                return new,True
            return cache[key],False
        def block(col):
            bad = set()
            for v,J in enumerate(I):
                if v==t: continue
                avail = [i for i in J if not fixed.get(i,False)]
                for q in (2,3):
                    if len(avail)<q: continue
                    d,first = gate(("deg",v,q))
                    if first:
                        for C in combinations(avail,len(avail)-q+1):
                            s.add_clause([-d]+[-i for i in C])
                    patterns = set()
                    for T in combinations(colors,q-1):
                        cut = tuple(i for i in avail if col[ends[v][i]] not in T)
                        if len(avail)-len(cut)>=q and not any(i in fixed for i in cut):
                            patterns.add(cut)
                    for cut in patterns:
                        if any(len(z)<len(cut) and set(z).issubset(cut) for z in patterns):
                            continue
                        if not cut:
                            bad.add(d)
                        else:
                            g,first = gate((v,q,cut))
                            if first:
                                s.add_clause([-g,d])
                                for i in cut: s.add_clause([-g,i])
                            bad.add(g)
            s.add_clause(sorted(bad))
        while True:
            M = rooted(s,arcs)
            if M is None:
                return "COVERED",ncol,len(cache),round(monotonic()-begin,2)
            cut = {i for i in range(1,49) if i in M}
            N = [sorted(u for i,u in ends[v].items() if i not in cut) for v in range(19)]
            assert set(N[t])==set(keep)
            col = coloring(N,keep)
            if col is None:
                return "HIT",ncol,[E[i-1] for i in sorted(cut)]
            block(col)
            ncol += 1
            if monotonic()-begin > budget:
                return "TIME",ncol,len(cache),round(monotonic()-begin,2)

for h in range(4):
    T = reps(h)
    print("TARGET ORBITS",h+1,len(T),T,flush=True)
    print("HUB",h+1,search(h,0,(1,2,3),45),flush=True)
```

