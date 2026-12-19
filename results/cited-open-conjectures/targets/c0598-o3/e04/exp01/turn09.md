```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic

# In the dominating-P4 branch, any choice of one private neighbor per
# path vertex gives a valid anchor. Use ALL such choices, not just the
# first pinned quadruple. In each branch choose the largest anchor code
# occurring in the graph, allowing reversal of the P4.
start = monotonic()
end = start + 245

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def join(A,u,v):
    A[u] |= 1<<v
    A[v] |= 1<<u

def append(A,m):
    n = len(A)
    return tuple(a|(((m>>i)&1)<<n) for i,a in enumerate(A))+(m,)

p4edges = list(combinations(range(4),2))
revbit = [p4edges.index((3-j,3-i)) for i,j in p4edges]
def canon(code):
    return min(code,sum(((code>>i)&1)<<j for i,j in enumerate(revbit)))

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

def has6(A):
    for six in combinations(range(len(A)),6):
        T = six[:5]
        k = sum(((A[T[i]]>>T[j])&1)<<h for h,(i,j) in enumerate(ij))
        t = sum(((A[six[5]]>>v)&1)<<j for j,v in enumerate(T))
        if t in forbid[k]:
            return True
    return False

def anchor(c):
    A = [0]*8
    for i in range(3):
        join(A,i,i+1)
    for i in range(4):
        join(A,i,i+4)
    for j,(u,v) in enumerate(p4edges):
        if c>>j&1:
            join(A,4+u,4+v)
    return tuple(A)

validcodes = {canon(i) for i in range(64) if not has6(anchor(i))}
assert len(validcodes)==10
print("P6_free_8pin_anchor_codes_mod_reversal",sorted(validcodes),flush=True)

# For fixed pins, list exactly the six edge decisions for every choice
# of four private neighbors involving one or both indicated new vertices.
# Decisions are constants, bits of the first/second trace, or their link.
def private_rules(A,role1,role2=None):
    n = len(A)
    new = 1 if role2 is None else 2
    roles = [role1] if new==1 else [role1,role2]
    if any(r not in (1,2,4,8) for r in roles) or len(set(roles))!=new:
        return []
    pools = [[v for v in range(4,n) if A[v]&15==1<<i] for i in range(4)]
    for j,r in enumerate(roles):
        pools[r.bit_length()-1] = [n+j]
    rules = []
    for q in product(*pools):
        fixed = link = 0
        terms = [[],[]]
        for j,(i,h) in enumerate(p4edges):
            a,b = sorted((q[i],q[h]))
            if b<n:
                fixed |= ((A[a]>>b)&1)<<j
            elif a<n:
                terms[b-n].append((a,j))
            else:
                link = 1<<j
        rules.append((fixed,terms[0],terms[1],link))
    return rules

def keybits(x,terms):
    return sum(((x>>v)&1)<<j for v,j in terms)

stats = Counter()
class Budget(Exception):
    pass
def clock():
    if monotonic()>end:
        raise Budget

@lru_cache(maxsize=256)
def move_table(A):
    n = len(A)
    cop = list(combinations_with_replacement(range(n),3))
    ci = {c:j for j,c in enumerate(cop)}
    nb = [list(bits(a|(1<<i))) for i,a in enumerate(A)]
    moves = [tuple(sorted({ci[tuple(sorted(t))] for t in product(nb[u],nb[v],nb[w])}))
             for u,v,w in cop]
    return cop,moves

class Arena:
    def __init__(self,A,parent_masks,allowedcodes):
        clock()
        stats["arena_builds"] += 1
        self.A = A
        n = len(A)
        # Each unpinned vertex must touch the dominating path and project
        # to a possible type at its parent. Multiplicity is unbounded.
        candidates = sorted({m for t in parent_masks for m in (t,t|(1<<(n-1)))})
        cuts = []
        for T in combinations(range(n),5):
            k = sum(((A[T[i]]>>T[j])&1)<<h for h,(i,j) in enumerate(ij))
            sub = sum(1<<v for v in T)
            cuts.extend((sub,sum(1<<v for j,v in enumerate(T) if p>>j&1))
                        for p in forbid[k])
        dom = []
        canon_ok = [canon(c) in allowedcodes for c in range(64)]
        rules = {r:private_rules(A,r) for r in (1,2,4,8)}
        for m in candidates:
            if not m&15 or any(m&s==p for s,p in cuts):
                continue
            if any(not canon_ok[f|keybits(m,ts)] for f,ts,_,_ in rules.get(m&15,())):
                continue
            dom.append(m)
        self.dom = dom
        N = len(dom)
        allm = (1<<N)-1
        cols = [sum(((m>>v)&1)<<i for i,m in enumerate(dom)) for v in range(n)]
        pos,neg = [allm]*N,[allm]*N
        for Q in combinations(range(n),4):
            k = sum(((A[Q[i]]>>Q[j])&1)<<h for h,(i,j) in enumerate(ij) if j<4)
            sub = [allm]
            for v in Q:
                sub = [s & ~cols[v] for s in sub]+[s & cols[v] for s in sub]
            for t,src in enumerate(sub):
                if not src:
                    continue
                drops = [0,0]
                for pat in forbid[k|expand[t]]:
                    drops[pat>>4] |= sub[pat&15]
                for rows,drop in zip((neg,pos),drops):
                    if drop:
                        keep = ~drop
                        for j in bits(src):
                            rows[j] &= keep
        # These exclusions concern induced anchors made with BOTH outside
        # vertices. Their unknown mutual edge is checked in both states.
        pvt = {r:[i for i,m in enumerate(dom) if m&15==r] for r in (1,2,4,8)}
        for r,s in combinations(pvt,2):
            for f,tx,ty,link in private_rules(A,r,s):
                groups = defaultdict(int)
                for j in pvt[s]:
                    groups[keybits(dom[j],ty)] |= 1<<j
                for i in pvt[r]:
                    fi = f|keybits(dom[i],tx)
                    for key,mask in groups.items():
                        for rows,extra in ((neg,0),(pos,link)):
                            if not canon_ok[fi|key|extra]:
                                rows[i] &= ~mask
                                for j in bits(mask):
                                    rows[j] &= ~(1<<i)
        small = (1<<n)-1
        self.R = [a|(1<<u)|(cols[u]<<n) for u,a in enumerate(A)]
        self.pos = [a|(cols[u]<<n) for u,a in enumerate(A)]
        self.neg = [(small&~(a|(1<<u)))|((allm^cols[u])<<n) for u,a in enumerate(A)]
        for i,m in enumerate(dom):
            self.R.append(m|((pos[i]|(1<<i))<<n))
            self.pos.append(m|(pos[i]<<n))
            self.neg.append((small^m)|(neg[i]<<n))
        self.cop,self.moves = move_table(A)

    def test(self,support,restriction):
        clock()
        stats["arena_tests"] += 1
        n = len(self.A)
        small = (1<<n)-1
        active = small | (sum(1<<i for i,m in enumerate(self.dom)
                              if (m&restriction) in support)<<n)
        R = self.R
        E = [active&~(R[u]|R[v]|R[w]) for u,v,w in self.cop]
        rd = 0
        while True:
            if 0 in E:
                stats["cop_exclusions"] += 1
                return ("cop",self.cop[E.index(0)],rd)
            cache = {}
            for m in set(E):
                z = 0
                for v in bits(m):
                    z |= R[v]
                cache[m] = z
            rep = [cache[m] for m in E]
            F = []
            for m,js in zip(E,self.moves):
                for j in js:
                    m &= rep[j]
                    if not m:
                        break
                F.append(m)
            rd += 1
            if F==E:
                break
            E = F

        # Exact necessary witness check on the small guard residues.
        # Distinct unpinned vertices may have equal types; pins may not
        # repeat. Both signed compatibility relations are overestimates.
        def exists(S,k,cycle):
            nodes = 0
            def rec(slots,i):
                nonlocal nodes
                if i==k:
                    return True
                nodes += 1
                if nodes>350:
                    return True  # unknown; never exclude on this basis
                for u in bits(slots[0]):
                    new = []
                    for j,mask in enumerate(slots[1:],i+1):
                        edge = j==i+1 or (cycle and i==0 and j==k-1)
                        q = mask & (self.pos if edge else self.neg)[u]
                        if not q:
                            break
                        new.append(q)
                    else:
                        if rec(new,i+1):
                            return True
                return False
            return rec([S]*k,0)
        for k in (2,1):
            residues = []
            for g in combinations(range(n),k):
                S = active
                for u in g:
                    S &= ~R[u]
                residues.append((S.bit_count(),g,S))
            for size,g,S in sorted(residues):
                if size>28:
                    break
                ok = (any(exists(S,h,True) for h in (4,5,6)) if k==2
                      else exists(S,5,False))
                if not ok:
                    stats["missing_witness_exclusions"] += 1
                    return ("no_hole" if k==2 else "no_P5",g,size)
        return None

def peel(A,allowed):
    n = len(A)
    mask = (1<<n)-1
    root = Arena(A,range(1<<(n-1)),allowed)
    support = set(root.dom)
    children = {}
    rounds = []
    while True:
        cert = root.test(support,mask)
        if cert:
            return True,rounds,cert
        removed = []
        # Private types first: they can also change the chosen anchor.
        for m in sorted(support,key=lambda m:((m&15).bit_count(),m.bit_count(),m)):
            clock()
            if m not in children:
                children[m] = Arena(append(A,m),support,allowed)
            cert = children[m].test(support,mask)
            if cert:
                removed.append(m)
                support.remove(m)
                stats["peeled_types"] += 1
        rounds.append((len(removed),len(support)))
        if not removed:
            return False,rounds,tuple(sorted(support))

try:
    # First seek unconditional exclusions; only delete an anchor pattern
    # globally if a counterexample containing it has been ruled out.
    allowed = set(validcodes)
    while True:
        before = set(allowed)
        for c in sorted(before,reverse=True):
            done,h,cert = peel(anchor(c),allowed)
            print("UNCONDITIONAL_ANCHOR",c,"closed",done,"type_peel_rounds",h,
                  "certificate_or_residual_type_count",cert if done else len(cert),
                  "seconds",round(monotonic()-start,1),flush=True)
            if done:
                allowed.remove(c)
        if before==allowed:
            break

    # Disjoint cases by the largest canonical code appearing. Codes
    # already excluded above cannot appear even as non-maximal choices.
    unresolved = []
    for c in sorted(allowed):
        permitted = {a for a in allowed if a<=c}
        done,h,cert = peel(anchor(c),permitted)
        print("MAXIMUM_ANCHOR",c,"permitted",sorted(permitted),"closed",done,
              "type_peel_rounds",h,"certificate_or_residual_type_count",
              cert if done else len(cert),"seconds",round(monotonic()-start,1),flush=True)
        if not done:
            unresolved.append(c)
    print("ALL_ORDERS_DOMINATING_P4_BRANCH","unresolved_maximum_codes",unresolved,
          "three_cops_suffice_for_entire_branch",not unresolved,flush=True)
except Budget:
    print("TIMEOUT; only completed anchor exclusions apply",flush=True)
print("totals",dict(stats),"seconds",round(monotonic()-start,2))
```
