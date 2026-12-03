```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
from pysat.solvers import Minisat22

# A four-cop P6-free graph must contain C6: otherwise it is free of
# every hole of length >=6 and the paper's cited long-hole bound gives 3.
# Test the branch in which one such C6 dominates. No bag sizes, twin
# assumptions, or assumptions about edges outside the pins are imposed.
start = monotonic()
deadline = start + 245

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def append(A,m):
    return tuple(a|(((m>>v)&1)<<len(A)) for v,a in enumerate(A))+(m,)

def project(m,T):
    return sum(((m>>v)&1)<<i for i,v in enumerate(T))

def connected(A,S):
    seen = f = S & -S
    while f:
        q = 0
        for v in bits(f):
            q |= A[v]
        f = q&S&~seen
        seen |= f
    return seen==S

C = tuple((1<<((u-1)%6))|(1<<((u+1)%6)) for u in range(6))
group = [tuple((a+s*u)%6 for u in range(6)) for a in range(6) for s in (-1,1)]
ij = list(combinations(range(5),2))
forbid = defaultdict(set)
for p in permutations(range(6)):
    if p[0]<p[-1]:
        es = {tuple(sorted(ab)) for ab in zip(p,p[1:])}
        k = sum(1<<j for j,ab in enumerate(ij) if ab in es)
        forbid[k].add(sum(1<<j for j in range(5) if (j,5) in es))
assert sum(map(len,forbid.values()))==360
place = [ij.index((i,4)) for i in range(4)]
expand = [sum(((m>>i)&1)<<place[i] for i in range(4)) for m in range(16)]

def cuts(A):
    for T in combinations(range(len(A)),5):
        k = sum(((A[T[i]]>>T[j])&1)<<h for h,(i,j) in enumerate(ij))
        sub = sum(1<<v for v in T)
        for p in forbid[k]:
            yield sub,sum(1<<v for i,v in enumerate(T) if p>>i&1)

class Budget(Exception):
    pass

def clock():
    if monotonic()>deadline:
        raise Budget

stats = Counter()

class Arena:
    def __init__(self,A,parent=None):
        clock()
        stats["arena_builds"] += 1
        self.A = A
        n = len(A)
        cut = list(cuts(A))
        if parent is None:
            with Minisat22() as sat:
                sat.add_clause(list(range(1,7)))
                for sub,p in cut:
                    sat.add_clause([-(v+1) if p>>v&1 else v+1 for v in bits(sub)])
                dom = []
                while sat.solve():
                    model = sat.get_model()
                    m = sum(1<<i for i in range(n) if model[i]>0)
                    dom.append(m)
                    sat.add_clause([-(i+1) if m>>i&1 else i+1 for i in range(n)])
            dom.sort()
        else:
            dom = sorted(v for m in parent for v in (m,m|(1<<(n-1)))
                         if not any(v&sub==p for sub,p in cut))
        self.dom = dom
        N = len(dom)
        allm = (1<<N)-1
        cols = [sum(((m>>v)&1)<<i for i,m in enumerate(dom)) for v in range(n)]
        pos,neg = [allm]*N,[allm]*N
        for Q in combinations(range(n),4):
            k = sum(((A[Q[i]]>>Q[j])&1)<<h for h,(i,j) in enumerate(ij) if j<4)
            sub = [allm]
            for v in Q:
                sub = [z&~cols[v] for z in sub]+[z&cols[v] for z in sub]
            for t,src in enumerate(sub):
                if not src:
                    continue
                drops = [0,0]
                for pat in forbid[k|expand[t]]:
                    drops[pat>>4] |= sub[pat&15]
                for rows,drop in zip((neg,pos),drops):
                    if drop:
                        for i in bits(src):
                            rows[i] &= ~drop
        small = (1<<n)-1
        self.pos = [a|(cols[i]<<n) for i,a in enumerate(A)]
        self.neg = [(small&~(a|(1<<i)))|((allm^cols[i])<<n) for i,a in enumerate(A)]
        for i,m in enumerate(dom):
            self.pos.append(m|(pos[i]<<n))
            self.neg.append((small^m)|(neg[i]<<n))
        self.R = [a|(1<<i) for i,a in enumerate(self.pos)]
        self.cops = list(combinations_with_replacement(range(n),3))
        ix = {c:j for j,c in enumerate(self.cops)}
        nb = [list(bits(a|(1<<i))) for i,a in enumerate(A)]
        self.opts = [tuple(sorted({ix[tuple(sorted(t))] for t in product(nb[u],nb[v],nb[w])}))
                     for u,v,w in self.cops]
        # All pin-only witnesses; use these to know exactly when an
        # anticomplete witness MUST involve a further vertex.
        self.P,self.H = [],[]
        for k in (4,5,6):
            for T in combinations(range(n),k):
                m = sum(1<<u for u in T)
                deg = sorted((A[u]&m).bit_count() for u in T)
                if deg==[2]*k and connected(A,m):
                    self.H.append(m)
                if k==5 and deg==[1,1,2,2,2] and connected(A,m):
                    self.P.append(m)

    def test(self,support,choose=False):
        clock()
        stats["tests"] += 1
        n = len(self.A)
        small = (1<<n)-1
        active = small|(sum(1<<j for j,m in enumerate(self.dom) if m in support)<<n)
        R = self.R
        E = [active&~(R[u]|R[v]|R[w]) for u,v,w in self.cops]
        rd = 0
        while True:
            if 0 in E:
                return ("cop",self.cops[E.index(0)],rd),None
            cache = {}
            for m in set(E):
                z = 0
                for r in bits(m):
                    z |= R[r]
                cache[m] = z
            reply = [cache[m] for m in E]
            F = []
            for m,js in zip(E,self.opts):
                for j in js:
                    m &= reply[j]
                    if not m:
                        break
                F.append(m)
            rd += 1
            if E==F:
                break
            E = F

        def possible(S,k,cycle):
            nodes = 0
            def rec(slots,i):
                nonlocal nodes
                if i==k:
                    return True
                nodes += 1
                if nodes>500:
                    return True  # unknown never yields exclusion
                for u in bits(slots[0]):
                    new = []
                    for j,m in enumerate(slots[1:],i+1):
                        edge = j==i+1 or (cycle and i==0 and j==k-1)
                        q = m & (self.pos if edge else self.neg)[u]
                        if not q:
                            break
                        new.append(q)
                    else:
                        if rec(new,i+1):
                            return True
                return False
            return rec([S]*k,0)

        req = []
        for k in (3,2,1):
            for g in combinations(range(n),k):
                S = active
                for u in g:
                    S &= ~R[u]
                s = S&small
                already = (bool(s) if k==3 else
                           any(m&s==m for m in (self.H if k==2 else self.P)))
                if already:
                    continue
                if k!=3 and S.bit_count()<=24:
                    ok = (any(possible(S,h,True) for h in (4,5,6)) if k==2
                          else possible(S,5,False))
                    if not ok:
                        return ("no_hole" if k==2 else "no_P5",g,S.bit_count()),None
                extern = S>>n
                if not extern:
                    return ("no_required_exterior",g),None
                if choose:
                    req.append((extern.bit_count(),k,g,extern))
        return None,(min(req) if req else None)

def image(m,p):
    return (m & ~63)|sum(((m>>u)&1)<<p[u] for u in range(6))

def peel(ar,support,stab):
    n = len(ar.A)
    mask = (1<<n)-1
    support = set(support)
    children = {}
    rounds = []
    while True:
        cert,_ = ar.test(support)
        if cert:
            return cert,support,rounds
        removed = 0
        visited = set()
        for m in sorted(support,key=lambda z:(z.bit_count(),z)):
            if m in visited:
                continue
            orb = {image(m,p) for p in stab}
            assert orb<=support
            visited.update(orb)
            if m not in children:
                children[m] = Arena(append(ar.A,m),support)
            ch = children[m]
            cert,_ = ch.test({q for q in ch.dom if q&mask in support})
            if cert:
                support -= orb
                removed += len(orb)
                stats["removed_by_"+cert[0]] += len(orb)
        rounds.append((removed,len(support)))
        if not removed:
            return None,support,rounds

def split(ar,support,stab,levels):
    cert,support,h = peel(ar,support,stab)
    if cert:
        return True,("closed",cert,h)
    cert,w = ar.test(support,True)
    if cert:
        return True,("closed",cert,h)
    if not levels or not w:
        return False,("upper_game_only",len(support),w[:3] if w else None,h)
    width,k,g,choices = w
    n = len(ar.A)
    # The chosen guards are fixed setwise for this branch. The other
    # stabilizer elements must not be used to discard required choices.
    gcore = {v for v in g if v<6}
    subgrp = [p for p in stab if {p[v] for v in gcore}==gcore]
    todo = {ar.dom[j] for j in bits(choices)}
    unresolved = []
    groups = 0
    while todo:
        m = min(todo)
        orb = {image(m,p) for p in subgrp}
        assert orb<=todo
        todo -= orb
        ch = Arena(append(ar.A,m),support)
        stable = [p for p in subgrp if image(m,p)==m]
        done,info = split(ch,set(ch.dom),stable,levels-1)
        groups += 1
        if not done:
            unresolved.append((m,info))
    return not unresolved,("split",width,g,groups,len(unresolved),unresolved[:2])

try:
    root = Arena(C)
    initial = set(root.dom)
    rep = sorted({min(image(m,p) for p in group) for m in initial})
    print("DOMINATING_C6","one_vertex_SAT_types",len(initial),
          "dihedral_representatives",rep,flush=True)
    cert,S,h = peel(root,initial,group)
    print("ROOT_PEEL",cert,h,"remaining_traces",sorted(S),flush=True)
    if cert:
        print("ALL_ORDERS_DOMINATING_C6_EXCLUDED",cert,flush=True)
    else:
        cert,w = root.test(S,True)
        print("ROOT_CHEAPEST_REQUIRED_EXTENSION",w[:3] if w else None,flush=True)
        if w is not None:
            width,k,g,choices = w
            subgrp = [p for p in group if {p[v] for v in g}==set(g)]
            todo = {root.dom[j] for j in bits(choices)}
            open_cases = []
            while todo:
                m = min(todo)
                orb = {image(m,p) for p in subgrp}
                assert orb<=todo
                todo -= orb
                ch = Arena(append(C,m),S)
                stab = [p for p in subgrp if image(m,p)==m]
                done,info = split(ch,set(ch.dom),stab,1)
                print("REQUIRED_TRACE_BRANCH",m,"orbit",len(orb),"closed",done,
                      "detail",info,"seconds",round(monotonic()-start,2),flush=True)
                if not done:
                    open_cases.append(m)
            print("ALL_ORDERS_DOMINATING_C6_BRANCH","open_required_trace_reps",open_cases,
                  "all_excluded",not open_cases,flush=True)
except Budget:
    print("TIMEOUT; incomplete branch is not an exclusion",flush=True)
print("totals",dict(stats),"seconds",round(monotonic()-start,2),flush=True)
```
