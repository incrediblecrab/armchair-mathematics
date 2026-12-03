```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Minisat22

# A dominating C6 is already excluded: each four consecutive vertices
# dominate exactly its closed neighborhood. Move the SAT boundary out
# by one: pin every vertex missed by the C6, allowing unrestricted
# multiplicities and edges for all vertices which do see the cycle.
start = monotonic()
end = start + 255

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def append(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)

C = tuple((1<<((u-1)%6))|(1<<((u+1)%6)) for u in range(6))
dih = [tuple((a+s*u)%6 for u in range(6)) for a in range(6) for s in (-1,1)]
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

cycuts = list(cuts(C))
types = [m for m in range(64) if not any(m&s==p for s,p in cycuts)]
for a in range(6):
    consecutive = sum(1<<((a+j)%6) for j in range(4))
    assert [m for m in types if not m&consecutive]==[0]
print("C6_trace_domain_including_empty",len(types),
      "four_consecutive_vertices_have_same_closed_neighborhood_as_C6",True,
      "so_dominating_C6_excluded_by_dominating_P4_result",flush=True)

def image(m,p):
    return (m & ~63)|sum(((m>>i)&1)<<p[i] for i in range(6))

class Budget(Exception):
    pass

def clock():
    if monotonic()>deadline:
        raise Budget

@lru_cache(maxsize=180)
def move_table(A):
    n = len(A)
    cops = list(combinations_with_replacement(range(n),3))
    ix = {c:j for j,c in enumerate(cops)}
    nb = [list(bits(a|(1<<i))) for i,a in enumerate(A)]
    opts = [tuple(sorted({ix[tuple(sorted(t))] for t in product(nb[u],nb[v],nb[w])}))
            for u,v,w in cops]
    return cops,opts

def connected(A,S):
    seen = f = S&-S
    while f:
        q = 0
        for v in bits(f):
            q |= A[v]
        f = q&S&~seen
        seen |= f
    return seen==S

stats = Counter()

class Arena:
    def __init__(self,A,parent=None):
        clock()
        stats["builds"] += 1
        self.A = A
        n = len(A)
        cut = list(cuts(A))
        if parent is None:
            with Minisat22() as sat:
                sat.add_clause(list(range(1,7)))
                for i in range(6,n):
                    sat.add_clause([i+1,-i-1])
                for sub,pat in cut:
                    sat.add_clause([-(v+1) if pat>>v&1 else v+1 for v in bits(sub)])
                dom = []
                while sat.solve():
                    M = sat.get_model()
                    m = sum(1<<i for i in range(n) if M[i]>0)
                    dom.append(m)
                    sat.add_clause([-(i+1) if m>>i&1 else i+1 for i in range(n)])
            dom.sort()
        else:
            dom = sorted(v for m in parent for v in (m,m|(1<<(n-1)))
                         if not any(v&sub==pat for sub,pat in cut))
        self.dom = dom
        allm = (1<<len(dom))-1
        col = [sum(((m>>v)&1)<<i for i,m in enumerate(dom)) for v in range(n)]
        pos,neg = [allm]*len(dom),[allm]*len(dom)
        for Q in combinations(range(n),4):
            k = sum(((A[Q[i]]>>Q[j])&1)<<h for h,(i,j) in enumerate(ij) if j<4)
            sub = [allm]
            for v in Q:
                sub = [m&~col[v] for m in sub]+[m&col[v] for m in sub]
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
        self.pos = [a|(col[i]<<n) for i,a in enumerate(A)]
        self.neg = [(small&~(a|(1<<i)))|((allm^col[i])<<n) for i,a in enumerate(A)]
        for i,m in enumerate(dom):
            self.pos.append(m|(pos[i]<<n))
            self.neg.append((small^m)|(neg[i]<<n))
        self.R = [a|(1<<i) for i,a in enumerate(self.pos)]
        self.cops,self.opts = move_table(A)
        self.P,self.H,self.Q = [],[],[]
        for k in (4,5,6):
            for T in combinations(range(n),k):
                m = sum(1<<i for i in T)
                deg = sorted((A[v]&m).bit_count() for v in T)
                if deg==[2]*k and connected(A,m):
                    self.H.append(m)
                if k==5 and deg==[1,1,2,2,2] and connected(A,m):
                    self.P.append(m)
                if k==4 and deg in ([1,1,2,2],[1,2,2,3]) and connected(A,m):
                    self.Q.append(T)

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
                if nodes>250:
                    return True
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
        # A proposed counterexample cannot have a dominating P4 or paw
        # (two completed order-independent exclusions). Thus each pinned
        # such quartet needs an anticomplete vertex, just as a triple does.
        for k,guards in ((4,self.Q),(3,combinations(range(n),3)),
                         (2,combinations(range(n),2)),(1,combinations(range(n),1))):
            for g in guards:
                S = active
                for v in g:
                    S &= ~R[v]
                s = S&small
                already = bool(s) if k>=3 else any(m&s==m for m in (self.H if k==2 else self.P))
                if already:
                    continue
                if k<=2 and S.bit_count()<=24:
                    yes = (any(possible(S,h,True) for h in (4,5,6))
                           if k==2 else possible(S,5,False))
                    if not yes:
                        return ("no_hole" if k==2 else "no_P5",g,S.bit_count()),None
                ext = S>>n
                if not ext:
                    return ("dominating_P4_or_paw" if k==4 else "missing_witness",g),None
                if choose:
                    req.append((ext.bit_count(),k,g,ext))
        return None,(min(req) if req else None)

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
                stats["peeled_"+cert[0]] += len(orb)
        rounds.append((removed,len(support)))
        if not removed:
            return None,support,rounds

def split(ar,support,stab,levels):
    cert,S,h = peel(ar,support,stab)
    if cert:
        return True,(cert,h)
    cert,w = ar.test(S,True)
    if cert:
        return True,(cert,h)
    if not levels or not w:
        return False,("upper_game_only",len(S),w[:3] if w else None)
    width,k,g,choices = w
    gcore = {v for v in g if v<6}
    subgrp = [p for p in stab if {p[v] for v in gcore}==gcore]
    todo = {ar.dom[j] for j in bits(choices)}
    unresolved = []
    tested = 0
    while todo:
        m = min(todo)
        orb = {image(m,p) for p in subgrp}
        assert orb<=todo
        todo -= orb
        ch = Arena(append(ar.A,m),S)
        stable = [p for p in subgrp if image(m,p)==m]
        done,info = split(ch,set(ch.dom),stable,levels-1)
        tested += 1
        if not done:
            unresolved.append((m,info))
    return not unresolved,("split",width,g,tested,len(unresolved),unresolved[:2])

# In the two-missed-vertices cases, specify only their mutual adjacency;
# no condition is imposed on adjacency to cycle-neighbor vertices.
for h,(q,edge) in enumerate(((1,False),(2,False),(2,True))):
    deadline = monotonic()+(end-monotonic())/(3-h)
    A = append(C,0)
    if q==2:
        A = append(A,1<<6 if edge else 0)
    try:
        root = Arena(A)
        cert,S,hist = peel(root,root.dom,dih)
        print("MISSED",q,"edge",edge,"root_types",len(root.dom),"peel",hist,
              "root_certificate",cert,flush=True)
        if cert:
            print("ALL_ORDERS_BRANCH_EXCLUDED",q,edge,flush=True)
            continue
        # By connectedness, vertex 6 (or its component among missed
        # vertices) must see a connector. For an adjacent missed pair,
        # relabel the ends so that vertex 6 sees one.
        connectors = {m for m in S if m>>6&1}
        branches = sorted({min(image(m,p) for p in dih) for m in connectors})
        print("CONNECTOR_ORBITS",q,edge,branches,flush=True)
        unresolved = []
        for m in branches:
            ch = Arena(append(A,m),S)
            stab = [p for p in dih if image(m,p)==m]
            done,info = split(ch,set(ch.dom),stab,1 if q==1 else 0)
            print("CONNECTOR",q,edge,m,"closed",done,"detail",info,
                  "seconds",round(monotonic()-start,1),flush=True)
            if not done:
                unresolved.append(m)
        print("COMPLETED_BRANCH",q,edge,"unresolved_connector_orbits",unresolved,
              "all_orders_excluded",not unresolved,flush=True)
    except Budget:
        print("TIMEOUT",q,edge,"only_completed_exclusions_apply",flush=True)
print("totals",dict(stats),"seconds",round(monotonic()-start,2))
```
