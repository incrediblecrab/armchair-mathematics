```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
from pysat.solvers import Minisat22

# Pin the requested induced P5 itself. Bound only the number of vertices
# it misses, not the order of the graph or the multiplicities of traces.
# For q=1,2 we study a minimum-order counterexample having an induced P5
# missing at most q vertices. An exterior vertex v cannot have N(v) <= N[u]
# for another vertex u: delete v and project the robber from v to u. If
# capture of the projection leaves the robber on v, the cop on u guards
# every exit from v while a second cop approaches. Deletion preserves the
# pinned P5, connectedness, and the bound on the number of missed vertices.
start = monotonic()
end = start + 255

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def append(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)

P = tuple(sum(1<<j for j in range(5) if abs(i-j)==1) for i in range(5))
ij = list(combinations(range(5),2))
forbid = defaultdict(set)
for p in permutations(range(6)):
    if p[0]<p[-1]:
        es = {tuple(sorted(ab)) for ab in zip(p,p[1:])}
        k = sum(1<<i for i,ab in enumerate(ij) if ab in es)
        forbid[k].add(sum(1<<j for j in range(5) if (j,5) in es))
assert sum(map(len,forbid.values()))==360
place = [ij.index((i,4)) for i in range(4)]
expand = [sum(((m>>i)&1)<<place[i] for i in range(4)) for m in range(16)]

def cuts(A):
    for T in combinations(range(len(A)),5):
        k = sum(((A[T[i]]>>T[j])&1)<<h for h,(i,j) in enumerate(ij))
        sub = sum(1<<v for v in T)
        for p in forbid[k]:
            yield sub,sum(1<<v for j,v in enumerate(T) if p>>j&1)

types = [m for m in range(32) if all(m&s!=p for s,p in cuts(P))]
assert all(not m or (m&15 and m&30) for m in types)
print("P5_traces",len(types),"nonempty_traces_hit_both_consecutive_P4s",True,
      "zero_missed_excluded_by_dominating_P4",flush=True)

def connected(A,S):
    seen = f = S&-S
    while f:
        q = 0
        for u in bits(f):
            q |= A[u]
        f = q&S&~seen
        seen |= f
    return seen==S

def rev(m):
    return (m & ~31)|sum(((m>>i)&1)<<(4-i) for i in range(5))

class Budget(Exception):
    pass

def clock():
    if monotonic()>deadline:
        raise Budget

@lru_cache(maxsize=60)
def moves(A):
    cop = list(combinations_with_replacement(range(len(A)),3))
    ix = {c:j for j,c in enumerate(cop)}
    nb = [list(bits(a|(1<<i))) for i,a in enumerate(A)]
    return cop,[tuple(sorted({ix[tuple(sorted(t))] for t in product(nb[u],nb[v],nb[w])}))
                for u,v,w in cop]

stats = Counter()

class Arena:
    def __init__(self,A,parent=None):
        clock()
        stats["builds"] += 1
        self.A = A
        n = len(A)
        cut = list(cuts(A))
        if parent is None:
            dom = []
            with Minisat22() as sat:
                sat.add_clause(list(range(1,6)))
                for j in range(5,n):
                    sat.add_clause([j+1,-j-1])
                for s,p in cut:
                    sat.add_clause([-(v+1) if p>>v&1 else v+1 for v in bits(s)])
                while sat.solve():
                    M = sat.get_model()
                    m = sum(1<<j for j in range(n) if M[j]>0)
                    dom.append(m)
                    sat.add_clause([-(j+1) if m>>j&1 else j+1 for j in range(n)])
            dom.sort()
        else:
            cut = [(s,p) for s,p in cut if s>>(n-1)]
            dom = sorted(v for m in parent for v in (m,m|(1<<(n-1)))
                         if not any(v&s==p for s,p in cut))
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
                for p in forbid[k|expand[t]]:
                    drops[p>>4] |= sub[p&15]
                for rows,drop in zip((neg,pos),drops):
                    if drop:
                        keep = ~drop
                        for i in bits(src):
                            rows[i] &= keep
        small = (1<<n)-1
        self.pos = [a|(cols[i]<<n) for i,a in enumerate(A)]
        self.neg = [(small&~(a|(1<<i)))|((allm^cols[i])<<n) for i,a in enumerate(A)]
        self.pos += [m|(pos[i]<<n) for i,m in enumerate(dom)]
        self.neg += [(small^m)|(neg[i]<<n) for i,m in enumerate(dom)]
        self.R = [a|(1<<i) for i,a in enumerate(self.pos)]
        self.cops,self.opts = moves(A)

        # For a pair of simultaneously present locations x,y, one outside
        # the P5, require a witness adjacent to x but outside N[y] when x
        # is deletable. A missing pinned witness forces an exterior one.
        self.foldpin = []
        self.foldtype = []
        for x in range(5,n):
            for y in range(n):
                if x!=y and not (self.pos[x]&self.neg[y]&small):
                    self.foldpin.append((x,y,(self.pos[x]&self.neg[y])>>n))
        for x in range(n,n+len(dom)):
            needs = []
            for y in range(n):
                w = self.pos[x]&self.neg[y]
                if not w&small:
                    needs.append(w>>n)
                if y>=5:
                    w = self.pos[y]&self.neg[x]
                    if not w&small:
                        needs.append(w>>n)
            self.foldtype.append(tuple(set(needs)))

        H,Ps,quart = [],[],[]
        for k in (4,5,6):
            for T in combinations(range(n),k):
                m = sum(1<<u for u in T)
                deg = sorted((A[u]&m).bit_count() for u in T)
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
        # Previously established: every induced C6 misses at least two
        # vertices. If q=1 was excluded, the same is true of every P5.
        for m in H+Ps:
            minimum = 2 if m.bit_count()==6 else min_missed if m in Ps else 0
            if not minimum:
                continue
            g = tuple(bits(m))
            S = (1<<(n+len(dom)))-1
            for u in g:
                S &= ~self.R[u]
            if (S&small).bit_count()<minimum:
                self.needs.append((7,g,S))

    def test(self,support,restriction):
        clock()
        stats["tests"] += 1
        n = len(self.A)
        small = (1<<n)-1
        ext = sum(1<<i for i,m in enumerate(self.dom) if m&restriction in support)
        while True:
            for x,y,T in self.foldpin:
                if not T&ext:
                    return ("fold_pin",x,y),None,ext
            drop = sum(1<<i for i in bits(ext) if any(not T&ext for T in self.foldtype[i]))
            if not drop:
                break
            ext &= ~drop
            stats["fold_type_deletions_across_tests"] += drop.bit_count()
        active = small|(ext<<n)
        best = None
        def need(g,opts,k):
            nonlocal best
            row = (opts.bit_count(),k,g,opts)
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
                for r in bits(m):
                    z |= self.R[r]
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
                return None,best,ext
            E = F

def peel(ar,support,sym):
    n = len(ar.A)
    mask = (1<<n)-1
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
            O = {m,rev(m)} if sym else {m}
            assert O<=support
            seen |= O
            if m not in children:
                children[m] = Arena(append(ar.A,m),support)
            cert,_,_ = children[m].test(support,mask)
            if cert:
                stats["peel_"+cert[0]] += len(O)
                support -= O
        hist.append((before,len(support)))
        if before==len(support):
            return None,support,w,hist

def tree(ar,support,sym,depth):
    cert,S,w,h = peel(ar,support,sym)
    if cert:
        return True,(cert,h)
    if not w or not depth:
        return False,("upper_game_only",len(S),w[:3] if w else None,h)
    width,k,g,ext = w
    # For a fold witness its two guards are ordered. Use no reflection
    # here, even if it would preserve the unordered guard set.
    chsym = sym and all(v>=5 or v==2 for v in g)
    todo = {ar.dom[j] for j in bits(ext)}
    unresolved = []
    reps = 0
    while todo:
        m = min(todo)
        O = {m,rev(m)} if chsym else {m}
        assert O<=todo
        todo -= O
        ch = Arena(append(ar.A,m),S)
        done,info = tree(ch,set(ch.dom),chsym and rev(m)==m,depth-1)
        reps += 1
        if not done:
            unresolved.append((m,info))
    return not unresolved,("split",width,k,g,reps,len(unresolved),unresolved[:1])

one_done = False
for j,(q,edge) in enumerate(((1,False),(2,True),(2,False))):
    deadline = min(end,monotonic()+(100 if j==0 else (end-monotonic())/(3-j)))
    # Dominating P5 is excluded unconditionally. Only promote the lower
    # bound to two missed vertices if this run has closed the q=1 case.
    min_missed = 2 if one_done else 1
    A = append(P,0)
    if q==2:
        A = append(A,1<<5 if edge else 0)
    try:
        root = Arena(A)
        cert,S,w,h = peel(root,root.dom,True)
        print("P5_MISSED",q,"edge",edge,"SAT_root_types",len(root.dom),"peel",h,
              "root_certificate",cert,flush=True)
        if cert:
            if q==1:
                one_done = True
            continue
        # With two adjacent misses at least one endpoint has a connector;
        # exchange the missed vertices before pinning it, if necessary.
        con = sorted({min(m,rev(m)) for m in S if m>>5&1})
        print("REQUIRED_CONNECTOR_REPRESENTATIVES",q,edge,con,flush=True)
        unresolved = []
        for m in con:
            ch = Arena(append(A,m),S)
            done,info = tree(ch,set(ch.dom),rev(m)==m,1 if q==1 else 0)
            print("CONNECTOR",q,edge,m,"closed",done,"detail",info,
                  "elapsed",round(monotonic()-start,1),flush=True)
            if not done:
                unresolved.append(m)
        if q==1:
            one_done = not unresolved
        print("COMPLETED_MINIMAL_GRAPH_CASE",q,edge,"unresolved",unresolved,
              "all_connectors_excluded",not unresolved,flush=True)
    except Budget:
        print("TIMEOUT",q,edge,"only_printed_completed_branches_count",flush=True)
print("every_P5_must_miss_at_least_two_certified",one_done,
      "totals",dict(stats),"seconds",round(monotonic()-start,2))
```
