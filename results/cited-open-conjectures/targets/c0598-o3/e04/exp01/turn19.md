```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
from pysat.solvers import Minisat22

# Finish the pinned-P5 experiment by allowing the path to miss an
# arbitrarily large clique. The rest of the graph is unrestricted.
# If the all-size branch remains open, test exactly three missed vertices.
start = monotonic()
end = start + 255

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def append(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)

P = tuple(sum(1<<j for j in range(5) if abs(j-i)==1) for i in range(5))
ij = list(combinations(range(5),2))
F = defaultdict(set)
for p in permutations(range(6)):
    if p[0]<p[-1]:
        es = {tuple(sorted(ab)) for ab in zip(p,p[1:])}
        k = sum(1<<j for j,e in enumerate(ij) if e in es)
        F[k].add(sum(1<<i for i in range(5) if (i,5) in es))
assert sum(map(len,F.values()))==360
expand = [sum(((m>>i)&1)<<ij.index((i,4)) for i in range(4)) for m in range(16)]

def project(m,T):
    return sum(((m>>v)&1)<<i for i,v in enumerate(T))

def connected(A,S):
    seen = f = S&-S
    while f:
        q = 0
        for v in bits(f):
            q |= A[v]
        f = q&S&~seen
        seen |= f
    return seen==S

class Timeout(Exception):
    pass

def clock():
    if monotonic()>deadline:
        raise Timeout

@lru_cache(maxsize=40)
def moves(A):
    cops = list(combinations_with_replacement(range(len(A)),3))
    ix = {c:j for j,c in enumerate(cops)}
    nb = [list(bits(a|(1<<i))) for i,a in enumerate(A)]
    return cops,[tuple({ix[tuple(sorted(t))] for t in product(nb[u],nb[v],nb[w])})
                 for u,v,w in cops]

class Arena:
    def __init__(self,A,parent=None):
        clock()
        stats["arenas"] += 1
        self.A = A
        n = len(A)
        missed = sum(1<<i for i in range(5,n) if not A[i]&31)
        assert all((A[i]|(1<<i))&missed==missed for i in bits(missed))
        cut = []
        for T in combinations(range(n),5):
            if parent is not None and T[-1]!=n-1:
                continue
            k = sum(((A[T[i]]>>T[j])&1)<<h for h,(i,j) in enumerate(ij))
            sub = sum(1<<v for v in T)
            cut.extend((sub,sum(1<<T[i] for i in bits(p))) for p in F[k])
        if parent is None:
            dom = []
            with Minisat22() as s:
                for i in range(n):
                    s.add_clause([i+1,-i-1])
                for i in bits(missed):
                    s.add_clause([1,2,3,4,5,i+1])
                if exact:
                    s.add_clause([1,2,3,4,5])
                for sub,p in cut:
                    s.add_clause([-(v+1) if p>>v&1 else v+1 for v in bits(sub)])
                while s.solve():
                    M = s.get_model()
                    m = sum(1<<i for i in range(n) if M[i]>0)
                    dom.append(m)
                    s.add_clause([-(i+1) if m>>i&1 else i+1 for i in range(n)])
            dom.sort()
        else:
            dom = sorted(x for m in parent for x in (m,m|(1<<(n-1)))
                         if (x&31 or (not exact and (x&missed)==missed))
                         and not any(x&s==p for s,p in cut))
        self.dom = dom
        full = (1<<len(dom))-1
        cols = [sum(((m>>v)&1)<<i for i,m in enumerate(dom)) for v in range(n)]
        pos,neg = [full]*len(dom),[full]*len(dom)
        for Q in combinations(range(n),4):
            k = sum(((A[Q[i]]>>Q[j])&1)<<h for h,(i,j) in enumerate(ij) if j<4)
            sub = [full]
            for v in Q:
                sub = [s&~cols[v] for s in sub]+[s&cols[v] for s in sub]
            for t,src in enumerate(sub):
                if not src:
                    continue
                drops = [0,0]
                for p in F[k|expand[t]]:
                    drops[p>>4] |= sub[p&15]
                for rows,drop in zip((neg,pos),drops):
                    if drop:
                        for i in bits(src):
                            rows[i] &= ~drop
        empties = sum(1<<i for i,m in enumerate(dom) if not m&31)
        for i in bits(empties):
            neg[i] &= ~empties
        small = (1<<n)-1
        self.pos = [a|(cols[i]<<n) for i,a in enumerate(A)]
        self.neg = [(small&~(a|(1<<i)))|((full^cols[i])<<n) for i,a in enumerate(A)]
        self.pos += [m|(pos[i]<<n) for i,m in enumerate(dom)]
        self.neg += [(small^m)|(neg[i]<<n) for i,m in enumerate(dom)]
        self.R = [a|(1<<i) for i,a in enumerate(self.pos)]
        self.cops,self.opts = moves(A)

        # In a minimum-order counterexample with this marked P5, no
        # exterior x can satisfy N(x) <= N[y]. Deleting x preserves the
        # marked path, and the set of missed vertices is still a clique.
        # For the exactly-three branch, deletion of a missed vertex gives
        # a previously excluded clique of size two (or smaller).
        self.foldpin = []
        self.foldtype = []
        for x in range(5,n):
            for y in range(n):
                if x!=y:
                    w = self.pos[x]&self.neg[y]
                    if not w&small:
                        self.foldpin.append((x,y,w>>n))
        for x in range(n,n+len(dom)):
            row = []
            for y in range(n):
                w = self.pos[x]&self.neg[y]
                if not w&small:
                    row.append(w>>n)
                if y>=5:
                    w = self.pos[y]&self.neg[x]
                    if not w&small:
                        row.append(w>>n)
            self.foldtype.append(tuple(set(row)))

        holes,ps,quart,c6 = [],[],[],[]
        for k in (4,5,6):
            for T in combinations(range(n),k):
                m = sum(1<<u for u in T)
                deg = sorted((A[v]&m).bit_count() for v in T)
                if deg==[2]*k and connected(A,m):
                    holes.append(m)
                    if k==6:
                        c6.append(T)
                if k==5 and deg==[1,1,2,2,2] and connected(A,m):
                    ps.append(m)
                if k==4 and deg in ([1,1,2,2],[1,2,2,3]) and connected(A,m):
                    quart.append(T)
        self.needs = []
        for k,gs in ((1,combinations(range(n),1)),(2,combinations(range(n),2)),
                     (3,combinations(range(n),3)),(4,quart),
                     (5,[tuple(bits(m)) for m in ps]),(6,c6)):
            for g in gs:
                S = (1<<(n+len(dom)))-1
                for u in g:
                    S &= ~self.R[u]
                s = S&small
                if k<=2:
                    ok = any(s&m==m for m in (holes if k==2 else ps))
                elif k<=4:
                    ok = bool(s)
                else:
                    # Each P5 misses >=2 vertices and cannot miss just
                    # two adjacent vertices. Each C6 misses >=2.
                    ok = s.bit_count()>=2
                    if k==5 and s.bit_count()==2:
                        a,b = list(bits(s))
                        ok = not (A[a]>>b&1)
                if not ok:
                    self.needs.append((k,g,S))

    def test(self,support,restriction):
        clock()
        stats["tests"] += 1
        n = len(self.A)
        small = (1<<n)-1
        ext = sum(1<<i for i,m in enumerate(self.dom) if m&restriction in support)
        while True:
            for x,y,T in self.foldpin:
                if not T&ext:
                    return ("fold",x,y),None,ext
            drop = sum(1<<i for i in bits(ext) if any(not T&ext for T in self.foldtype[i]))
            if not drop:
                break
            ext &= ~drop
        active = small|(ext<<n)
        best = None
        def need(g,choices,k):
            nonlocal best
            row = (choices.bit_count(),k,g,choices)
            if best is None or row<best:
                best = row
        for x,y,T in self.foldpin:
            need((x,y),T&ext,8)
        for k,g,T in self.needs:
            S = T&active
            choices = S>>n
            if not choices:
                return ("missing_witness",k,g),None,ext
            need(g,choices,k)
            if k<=2 and S.bit_count()<=24:
                def exists(L,cycle):
                    budget = 300
                    def rec(slots,i):
                        nonlocal budget
                        if not slots or budget<=0:
                            return True
                        budget -= 1
                        for v in bits(slots[0]):
                            qs = []
                            for j,M in enumerate(slots[1:],i+1):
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
                    return ("no_hole" if k==2 else "no_P5",g),None,ext
        E = [active&~(self.R[u]|self.R[v]|self.R[w]) for u,v,w in self.cops]
        rd = 0
        while True:
            if 0 in E:
                return ("cop",self.cops[E.index(0)],rd),None,ext
            cache = {}
            for m in set(E):
                z = 0
                for v in bits(m):
                    z |= self.R[v]
                cache[m] = z
            rep = [cache[m] for m in E]
            out = []
            for m,js in zip(E,self.opts):
                for j in js:
                    m &= rep[j]
                    if not m:
                        break
                out.append(m)
            rd += 1
            if out==E:
                return None,best,ext
            E = out

def image(m,p):
    return (m & ~((1<<len(p))-1))|sum(((m>>i)&1)<<v for i,v in enumerate(p))

def peel(ar,support,group):
    mask = (1<<len(ar.A))-1
    support = set(support)
    children = {}
    hist = []
    while True:
        cert,w,ext = ar.test(support,mask)
        if cert:
            return cert,support,w,hist
        support = {ar.dom[j] for j in bits(ext)}
        before = len(support)
        seen = set()
        for m in sorted(support,key=lambda z:(z.bit_count(),z)):
            if m in seen:
                continue
            orb = {image(m,p) for p in group}
            assert orb<=support
            seen |= orb
            if m not in children:
                children[m] = Arena(append(ar.A,m),support)
            cert,_,_ = children[m].test(support,mask)
            if cert:
                stats["peel_"+cert[0]] += len(orb)
                support -= orb
        hist.append((before,len(support)))
        if before==len(support):
            return None,support,w,hist

def tree(ar,support,group,depth):
    cert,S,w,hist = peel(ar,support,group)
    if cert:
        return True,(cert,hist)
    if not w or not depth:
        return False,("upper_game_only",len(S),w[:3] if w else None,hist)
    width,k,g,ext = w
    subgrp = [p for p in group if all(v>=len(p) or p[v]==v for v in g)]
    todo = {ar.dom[i] for i in bits(ext)}
    open_cases = []
    tried = 0
    while todo:
        m = min(todo)
        orb = {image(m,p) for p in subgrp}
        assert orb<=todo
        todo -= orb
        ch = Arena(append(ar.A,m),S)
        stab = [p for p in subgrp if image(m,p)==m]
        done,info = tree(ch,set(ch.dom),stab,depth-1)
        tried += 1
        if not done:
            open_cases.append((m,info))
    return not open_cases,("split",width,k,g,tried,len(open_cases),open_cases[:1])

for exact in (False,True):
    deadline = end if exact else start+145
    stats = Counter()
    # With at least three misses, any three of them give these pins.
    # Other missed vertices remain possible in the unbounded branch.
    A = P
    for v in range(5,8):
        A = append(A,sum(1<<u for u in range(5,v)))
    group = [tuple(path)+miss for path in (range(5),range(4,-1,-1))
             for miss in permutations(range(5,8))]
    case = "exactly_three" if exact else "arbitrary_clique_of_size_at_least_three"
    try:
        root = Arena(A)
        cert,S,w,hist = peel(root,root.dom,group)
        print("MISSED_CLIQUE",case,"initial_types",len(root.dom),"remaining",len(S),
              "root_peel",hist,"certificate",cert,flush=True)
        if cert:
            print("ALL_ORDERS_BRANCH_EXCLUDED",case,dict(stats),flush=True)
            if not exact:
                break
            continue
        # Distinguish the ordered pair of missed vertices 5 and 6.
        # Every witness for N(5) not contained in N[6] sees the path.
        choices = {m for m in S if m>>5&1 and not (m>>6&1)}
        subgrp = [p for p in group if p[5:7]==(5,6)]
        reps = sorted({min(image(m,p) for p in subgrp) for m in choices})
        print("PRIVATE_CONNECTOR_REPS",case,reps,flush=True)
        unresolved = []
        for m in reps:
            ch = Arena(append(A,m),S)
            stab = [p for p in subgrp if image(m,p)==m]
            done,info = tree(ch,set(ch.dom),stab,0)
            print("CONNECTOR",case,m,"closed",done,"detail",info,
                  "elapsed",round(monotonic()-start,1),flush=True)
            if not done:
                unresolved.append(m)
        print("COMPLETED",case,"unresolved_representatives",unresolved,
              "entire_branch_excluded",not unresolved,"counts",dict(stats),flush=True)
        if not unresolved and not exact:
            break
    except Timeout:
        print("TIMEOUT",case,"only_completed_exclusions_apply",dict(stats),flush=True)
```
