```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
from pysat.solvers import Minisat22

# Split the bounded-order search by a structural property that can also
# be excluded independently of order: a dominating quartet with no
# isolated vertex in its induced graph. P4 is the previous control case.
# With gamma >= 4, every such quartet has four distinct external private
# neighbors. Only their six mutual edges are initially unspecified.
start = monotonic()
end = start + 265

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

pairs = list(combinations(range(4),2))
ij = list(combinations(range(5),2))
forbid = defaultdict(set)
for p in permutations(range(6)):
    if p[0] < p[-1]:
        E = {tuple(sorted(ab)) for ab in zip(p,p[1:])}
        k = sum(1<<j for j,ab in enumerate(ij) if ab in E)
        forbid[k].add(sum(1<<i for i in range(5) if (i,5) in E))
assert sum(map(len,forbid.values())) == 360
place = [ij.index((i,4)) for i in range(4)]
expand = [sum(((m>>i)&1)<<place[i] for i in range(4)) for m in range(16)]

def relabel(c,p):
    return sum(((c>>j)&1)<<pairs.index(tuple(sorted((p[u],p[v]))))
               for j,(u,v) in enumerate(pairs))

def anchor(base,code):
    A = [0]*8
    for i in range(4):
        A[i] = 1<<(i+4)
        A[i+4] = 1<<i
    for j,(u,v) in enumerate(pairs):
        for off,c in [(0,base),(4,code)]:
            if c>>j&1:
                A[off+u] |= 1<<(off+v)
                A[off+v] |= 1<<(off+u)
    return tuple(A)

def sat_anchors(base):
    group = [p for p in permutations(range(4)) if relabel(base,p)==base]
    canon = [min(relabel(c,p) for p in group) for c in range(64)]
    found = {}
    cuts = 0
    with Minisat22() as s:
        for i in range(1,7):
            s.add_clause([i,-i])
        while s.solve():
            model = s.get_model()
            c = sum(1<<j for j in range(6) if model[j]>0)
            A = anchor(base,c)
            bad = False
            for six in combinations(range(8),6):
                T = six[:5]
                k = sum(((A[T[i]]>>T[j])&1)<<h for h,(i,j) in enumerate(ij))
                t = sum(((A[six[5]]>>v)&1)<<i for i,v in enumerate(T))
                if t in forbid[k]:
                    s.add_clause([-(j+1) if c>>j&1 else j+1
                                  for j,(u,v) in enumerate(pairs)
                                  if u+4 in six and v+4 in six])
                    cuts += 1
                    bad = True
            if not bad:
                orb = {relabel(c,p) for p in group}
                found[min(orb)] = len(orb)
                for z in orb:
                    s.add_clause([-(j+1) if z>>j&1 else j+1 for j in range(6)])
    return canon,found,cuts

def append(A,m):
    return tuple(a|(((m>>u)&1)<<len(A)) for u,a in enumerate(A))+(m,)

class Budget(Exception):
    pass

def clock():
    if monotonic()>limit:
        raise Budget

@lru_cache(maxsize=256)
def moves(A):
    n = len(A)
    cops = list(combinations_with_replacement(range(n),3))
    ix = {c:j for j,c in enumerate(cops)}
    nb = [list(bits(a|(1<<i))) for i,a in enumerate(A)]
    return cops,[tuple(sorted({ix[tuple(sorted(t))] for t in product(nb[u],nb[v],nb[w])}))
                 for u,v,w in cops]

def private(A,r,s=None):
    roles = [r] if s is None else [r,s]
    pools = [[v for v in range(4,len(A)) if A[v]&15==1<<i] for i in range(4)]
    for j,h in enumerate(roles):
        pools[h.bit_length()-1] = [len(A)+j]
    for q in product(*pools):
        fixed = link = 0
        terms = [[],[]]
        for j,(u,v) in enumerate(pairs):
            a,b = sorted((q[u],q[v]))
            if b<len(A):
                fixed |= ((A[a]>>b)&1)<<j
            elif a<len(A):
                terms[b-len(A)].append((a,j))
            else:
                link = 1<<j
        yield fixed,terms[0],terms[1],link

def proj(m,terms):
    return sum(((m>>v)&1)<<j for v,j in terms)

class Arena:
    def __init__(self,A,parent,ok):
        clock()
        self.A = A
        n = len(A)
        cuts = []
        for T in combinations(range(n),5):
            k = sum(((A[T[i]]>>T[j])&1)<<h for h,(i,j) in enumerate(ij))
            sub = sum(1<<v for v in T)
            cuts.extend((sub,sum(1<<v for i,v in enumerate(T) if p>>i&1))
                        for p in forbid[k])
        roles = (1,2,4,8)
        rules = {r:list(private(A,r)) for r in roles}
        dom = []
        for m in sorted({v for t in parent for v in (t,t|(1<<(n-1)))}):
            if (m&15 and not any(m&sub==pat for sub,pat in cuts)
                and all(ok[f|proj(m,ts)] for f,ts,_,_ in rules.get(m&15,()))):
                dom.append(m)
        self.dom = dom
        full = (1<<len(dom))-1
        cols = [sum(((m>>v)&1)<<j for j,m in enumerate(dom)) for v in range(n)]
        pos,neg = [full]*len(dom),[full]*len(dom)
        for Q in combinations(range(n),4):
            k = sum(((A[Q[i]]>>Q[j])&1)<<h for h,(i,j) in enumerate(ij) if j<4)
            sub = [full]
            for v in Q:
                sub = [m&~cols[v] for m in sub]+[m&cols[v] for m in sub]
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
        byrole = {r:[i for i,m in enumerate(dom) if m&15==r] for r in roles}
        for r,s in combinations(roles,2):
            for f,tx,ty,link in private(A,r,s):
                groups = defaultdict(int)
                for j in byrole[s]:
                    groups[proj(dom[j],ty)] |= 1<<j
                for i in byrole[r]:
                    fi = f|proj(dom[i],tx)
                    for key,mask in groups.items():
                        for rows,z in ((neg,0),(pos,link)):
                            if not ok[fi|key|z]:
                                rows[i] &= ~mask
                                for j in bits(mask):
                                    rows[j] &= ~(1<<i)
        small = (1<<n)-1
        self.pos = [a|(cols[i]<<n) for i,a in enumerate(A)]
        self.neg = [(small&~(a|(1<<i)))|((full^cols[i])<<n) for i,a in enumerate(A)]
        for i,m in enumerate(dom):
            self.pos.append(m|(pos[i]<<n))
            self.neg.append((small^m)|(neg[i]<<n))
        self.R = [a|(1<<i) for i,a in enumerate(self.pos)]
        self.cops,self.opts = moves(A)

    def test(self,support,mask):
        clock()
        n = len(self.A)
        active = (1<<n)-1 | (sum(1<<i for i,m in enumerate(self.dom)
                                  if m&mask in support)<<n)
        R = self.R
        E = [active & ~(R[u]|R[v]|R[w]) for u,v,w in self.cops]
        rd = 0
        while True:
            if 0 in E:
                return ("cop",self.cops[E.index(0)],rd)
            cache = {}
            for m in set(E):
                z = 0
                for v in bits(m):
                    z |= R[v]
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
                    return True  # Unknown is never grounds for exclusion.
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

        for k in (2,1):
            residues = []
            for g in combinations(range(n),k):
                S = active
                for u in g:
                    S &= ~R[u]
                if S.bit_count()<=24:
                    residues.append((S.bit_count(),g,S))
            for size,g,S in sorted(residues):
                ok = (any(possible(S,h,True) for h in (4,5,6)) if k==2
                      else possible(S,5,False))
                if not ok:
                    return ("no_hole" if k==2 else "no_P5",g,size)
        return None

def peel(A,ok):
    root = Arena(A,range(128),ok)
    support = set(root.dom)
    children = {}
    hist = []
    how = Counter()
    while True:
        ans = root.test(support,255)
        if ans:
            return True,hist,ans,dict(how)
        before = len(support)
        for m in sorted(support,key=lambda z:((z&15).bit_count(),z.bit_count(),z)):
            if m not in children:
                children[m] = Arena(append(A,m),support,ok)
            ans = children[m].test(support,255)
            if ans:
                support.remove(m)
                how[ans[0]] += 1
        hist.append((before,len(support)))
        if before==len(support):
            return False,hist,("upper_game_only",len(support)),dict(how)

shapes = [("P4_control",41),("C4",45),("claw",7),("paw",43),
          ("diamond",59),("K4",63),("2K2",33)]
for h,(name,base) in enumerate(shapes):
    share = (end-monotonic())/(len(shapes)-h)
    if share<=0:
        break
    limit = monotonic()+share
    canon,found,cuts = sat_anchors(base)
    allowed = set(found)
    print("SHAPE",name,"private_anchor_codes",sorted(found),"labelled",sum(found.values()),
          "SAT_P6_cuts",cuts,flush=True)
    try:
        while allowed:
            old = allowed.copy()
            for c in sorted(old,reverse=True):
                ok = [z in allowed for z in canon]
                closed,rounds,reason,removed = peel(anchor(base,c),ok)
                print("ANCHOR",name,c,"closed",closed,"peel",rounds,"end",reason,
                      "removed_by",removed,flush=True)
                if closed:
                    allowed.remove(c)
            if old==allowed:
                break
        unresolved = []
        for c in sorted(allowed):
            ok = [z in allowed and z<=c for z in canon]
            closed,rounds,reason,removed = peel(anchor(base,c),ok)
            print("MAX_CODE",name,c,"closed",closed,"peel",rounds,"end",reason,flush=True)
            if not closed:
                unresolved.append(c)
        print("SHAPE_RESULT",name,"all_orders_excluded",not unresolved,
              "unresolved_maximum_codes",unresolved,"elapsed",round(monotonic()-start,2),flush=True)
        if name=="P4_control":
            assert not unresolved
    except Budget:
        print("SHAPE_TIMEOUT",name,"not_unconditionally_excluded",sorted(allowed),
              "elapsed",round(monotonic()-start,2),flush=True)
```
