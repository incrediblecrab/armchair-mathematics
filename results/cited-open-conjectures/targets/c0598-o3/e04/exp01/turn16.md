```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
from pysat.solvers import Minisat22

# The doubled Petersen graph passed every static filter. Test whether
# retaining the Petersen core, but allowing arbitrary traces, edges and
# multiplicities, can improve its cop number. A second branch permits
# exactly one vertex anticomplete to the core.
start = monotonic()

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def append(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)

labels = list(combinations(range(5),2))
P = tuple(sum(1<<j for j,b in enumerate(labels) if not set(a)&set(b)) for a in labels)
group = [tuple(labels.index(tuple(sorted((s[a],s[b])))) for a,b in labels)
         for s in permutations(range(5))]
def image(m,s):
    return (m & ~1023)|sum(1<<s[j] for j in bits(m&1023))

ij = list(combinations(range(5),2))
forbid = defaultdict(set)
for p in permutations(range(6)):
    if p[0]<p[-1]:
        es = {tuple(sorted(ab)) for ab in zip(p,p[1:])}
        k = sum(1<<j for j,ab in enumerate(ij) if ab in es)
        forbid[k].add(sum(1<<j for j in range(5) if (j,5) in es))
assert sum(map(len,forbid.values()))==360
place = [ij.index((i,4)) for i in range(4)]
ex = [sum(((m>>i)&1)<<place[i] for i in range(4)) for m in range(16)]

def project(m,T):
    return sum(((m>>v)&1)<<i for i,v in enumerate(T))

def connected(A,S):
    seen = f = S & -S
    while f:
        z = 0
        for v in bits(f):
            z |= A[v]
        f = z&S&~seen
        seen |= f
    return seen==S

class Timeout(Exception):
    pass

def clock():
    if monotonic()>deadline:
        raise Timeout

@lru_cache(maxsize=64)
def moves(A):
    cops = list(combinations_with_replacement(range(len(A)),3))
    ix = {c:i for i,c in enumerate(cops)}
    nb = [list(bits(a|(1<<i))) for i,a in enumerate(A)]
    return cops,[tuple(sorted({ix[tuple(sorted(t))] for t in product(nb[u],nb[v],nb[w])}))
                 for u,v,w in cops]

class Arena:
    def __init__(self,A,parent=None):
        clock()
        self.A = A
        n = len(A)
        cut = set()
        for T in combinations(range(n),5):
            k = sum(((A[T[i]]>>T[j])&1)<<h for h,(i,j) in enumerate(ij))
            sub = sum(1<<v for v in T)
            for p in forbid[k]:
                cut.add((sub,sum(1<<v for i,v in enumerate(T) if p>>i&1)))
        if parent is None:
            dom = []
            with Minisat22() as s:
                s.add_clause(list(range(1,11)))
                for j in range(10,n):
                    s.add_clause([j+1,-j-1])
                for sub,p in cut:
                    s.add_clause([-(v+1) if p>>v&1 else v+1 for v in bits(sub)])
                while s.solve():
                    M = s.get_model()
                    m = sum(1<<i for i in range(n) if M[i]>0)
                    dom.append(m)
                    s.add_clause([-(i+1) if m>>i&1 else i+1 for i in range(n)])
            dom.sort()
        else:
            # All parent five-pin cuts already hold.
            cut = [(sub,p) for sub,p in cut if sub>>(n-1)]
            dom = sorted(v for m in parent for v in (m,m|(1<<(n-1)))
                         if not any(v&sub==p for sub,p in cut))
        self.dom = dom
        allm = (1<<len(dom))-1
        cols = [sum(((m>>v)&1)<<j for j,m in enumerate(dom)) for v in range(n)]
        pos,neg = [allm]*len(dom),[allm]*len(dom)
        for Q in combinations(range(n),4):
            k = sum(((A[Q[i]]>>Q[j])&1)<<h for h,(i,j) in enumerate(ij) if j<4)
            sub = [allm]
            for v in Q:
                sub = [m&~cols[v] for m in sub]+[m&cols[v] for m in sub]
            for t,src in enumerate(sub):
                if not src:
                    continue
                drops = [0,0]
                for p in forbid[k|ex[t]]:
                    drops[p>>4] |= sub[p&15]
                for rows,drop in zip((neg,pos),drops):
                    if drop:
                        keep = ~drop
                        for j in bits(src):
                            rows[j] &= keep
        small = (1<<n)-1
        self.pos = [a|(cols[i]<<n) for i,a in enumerate(A)]
        self.neg = [(small&~(a|(1<<i)))|((allm^cols[i])<<n) for i,a in enumerate(A)]
        for j,m in enumerate(dom):
            self.pos.append(m|(pos[j]<<n))
            self.neg.append((small^m)|(neg[j]<<n))
        self.R = [a|(1<<i) for i,a in enumerate(self.pos)]
        self.cops,self.opts = moves(A)
        # Exact necessary objects among pins. A missing object forces
        # at least one exterior vertex in the corresponding residue.
        H,Ps,quart = [],[],[]
        for k in (4,5,6):
            for T in combinations(range(n),k):
                m = sum(1<<i for i in T)
                deg = sorted((A[i]&m).bit_count() for i in T)
                if deg==[2]*k and connected(A,m):
                    H.append(m)
                if k==5 and deg==[1,1,2,2,2] and connected(A,m):
                    Ps.append(m)
                if k==4 and deg in ([1,1,2,2],[1,2,2,3]) and connected(A,m):
                    quart.append(T)
        self.needs = []
        for k,gs in ((1,combinations(range(n),1)),(2,combinations(range(n),2)),
                     (3,combinations(range(n),3)),(4,quart)):
            for g in gs:
                S = (1<<(n+len(dom)))-1
                for u in g:
                    S &= ~self.R[u]
                s = S&small
                already = bool(s) if k>=3 else any(m&s==m for m in (H if k==2 else Ps))
                if not already:
                    self.needs.append((k,g,S))

    def test(self,support,restriction):
        clock()
        n = len(self.A)
        small = (1<<n)-1
        active = small|(sum(1<<j for j,m in enumerate(self.dom)
                             if m&restriction in support)<<n)
        best = None
        for k,g,T in self.needs:
            S = T&active
            ext = S>>n
            if not ext:
                return ("missing_witness",g),None
            cand = (ext.bit_count(),k,g,ext)
            if best is None or cand<best:
                best = cand
            # Cheap signed witness impossibility. On reaching the node
            # budget we retain the branch, never falsely exclude it.
            if k<=2 and S.bit_count()<=20:
                def exists(L,cycle):
                    budget = 200
                    def rec(rest,i):
                        nonlocal budget
                        if not rest or budget<=0:
                            return True
                        budget -= 1
                        for v in bits(rest[0]):
                            qs = []
                            for j,M in enumerate(rest[1:],i+1):
                                adj = j==i+1 or (cycle and i==0 and j==L-1)
                                q = M & (self.pos if adj else self.neg)[v]
                                if not q:
                                    break
                                qs.append(q)
                            else:
                                if rec(qs,i+1):
                                    return True
                        return False
                    return rec([S]*L,0)
                if not any(exists(L,k==2) for L in ((4,5,6) if k==2 else (5,))):
                    return ("no_hole" if k==2 else "no_P5",g),None
        R = self.R
        E = [active&~(R[u]|R[v]|R[w]) for u,v,w in self.cops]
        rd = 0
        while True:
            if 0 in E:
                return ("cop",self.cops[E.index(0)],rd),None
            cache = {}
            for m in set(E):
                z = 0
                for v in bits(m):
                    z |= R[v]
                cache[m] = z
            rep = [cache[m] for m in E]
            F = []
            for m,js in zip(E,self.opts):
                for j in js:
                    m &= rep[j]
                    if not m:
                        break
                F.append(m)
            rd += 1
            if E==F:
                return None,best
            E = F

def peel(ar,support,stab):
    n = len(ar.A)
    mask = (1<<n)-1
    support = set(support)
    children = {}
    hist = []
    how = Counter()
    while True:
        cert,w = ar.test(support,mask)
        if cert:
            return cert,support,w,hist,dict(how)
        old = len(support)
        seen = set()
        for m in sorted(support,key=lambda m:(m.bit_count(),m)):
            if m in seen:
                continue
            orb = {image(m,p) for p in stab}
            assert orb<=support
            seen.update(orb)
            if m not in children:
                children[m] = Arena(append(ar.A,m),support)
            cert,_ = children[m].test(support,mask)
            if cert:
                support -= orb
                how[cert[0]] += len(orb)
        hist.append((old,len(support)))
        if old==len(support):
            return None,support,w,hist,dict(how)

def split(ar,support,stab,depth):
    cert,S,w,h,how = peel(ar,support,stab)
    if cert:
        return True,(cert,h,how)
    if not depth or not w:
        return False,("upper_game_only",len(S),w[:3] if w else None,h)
    width,k,g,choices = w
    gcore = {v for v in g if v<10}
    group2 = [p for p in stab if {p[v] for v in gcore}==gcore]
    todo = {ar.dom[j] for j in bits(choices)}
    unresolved = []
    tested = 0
    while todo:
        m = min(todo)
        orb = {image(m,p) for p in group2}
        assert orb<=todo
        todo -= orb
        ch = Arena(append(ar.A,m),S)
        stab2 = [p for p in group2 if image(m,p)==m]
        done,info = split(ch,set(ch.dom),stab2,depth-1)
        tested += 1
        if not done:
            unresolved.append((m,info))
    return not unresolved,("split",width,g,tested,len(unresolved),unresolved[:2])

for missed in (0,1):
    deadline = (start+150 if not missed else start+260)
    A = append(P,0) if missed else P
    try:
        root = Arena(A)
        cert,S,w,h,how = peel(root,root.dom,group)
        print("PETERSEN_CORE","exactly_missed",missed,"root_trace_count",len(root.dom),
              "root_orbits",len({min(image(m,s) for s in group) for m in root.dom}),
              "root_peel",h,"removals",how,"root_certificate",cert,flush=True)
        if cert:
            print("ALL_ORDERS_BRANCH_EXCLUDED",missed,flush=True)
            continue
        if missed:
            choices = {m for m in S if m>>10&1}
            stab = group  # vertex 10 needs a connector by connectedness
        elif w:
            _,_,g,ext = w
            choices = {root.dom[j] for j in bits(ext)}
            stab = [p for p in group if {p[v] for v in g}==set(g)]
        else:
            # The core itself is three-cop-win; split on any added type.
            choices,stab = S.copy(),group
        reps = sorted({min(image(m,s) for s in stab) for m in choices})
        print("REQUIRED_TRACE_REPS",missed,reps,flush=True)
        open_cases = []
        for m in reps:
            ch = Arena(append(A,m),S)
            stab2 = [p for p in stab if image(m,p)==m]
            done,info = split(ch,set(ch.dom),stab2,0)
            print("CASE",missed,m,"closed",done,"detail",info,
                  "seconds",round(monotonic()-start,1),flush=True)
            if not done:
                open_cases.append(m)
        print("COMPLETED",missed,"all_orders_excluded",not open_cases,
              "unresolved",open_cases,flush=True)
    except Timeout:
        print("TIMEOUT",missed,"only_completed_exclusions_apply",flush=True)
```
