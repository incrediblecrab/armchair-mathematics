```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
import shutil

start = monotonic()
T = list(combinations(range(1,10),3))
n = len(T)
B = [1 << i for i in range(n)]
U = (1 << n)-1
L = [sum(1 << x for x in t) for t in T]
N = [sum(B[j] for j in range(n) if not l & L[j]) for l in L]
D = [N[i] | B[i] for i in range(n)]
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def mask(p):
    return sum(B[i] for i in p)
def cycles(h, edge=None):
    def go(p,free):
        s,v = p[0],p[-1]
        cand = free & N[v]
        if len(p) >= 3:
            end = cand & N[s]
            if edge is None:
                end &= ~((B[p[1]]<<1)-1)
            for w in bits(end):
                yield p+(w,)
        if len(p)<5:
            for w in bits(cand & ~N[s]):
                yield from go(p+(w,),free & ~N[v] & ~B[w])
    if edge is not None:
        yield from go(edge,h & ~mask(edge))
    else:
        for i in bits(h):
            higher = h & ~((B[i]<<1)-1)
            for j in bits(higher & N[i]):
                yield from go((i,j),higher ^ B[j])
def signature(p):
    def sig(q):
        return tuple(sorted(sum(1 << j for j,v in enumerate(q) if x in T[v])
                            for x in range(1,10)))
    return min(sig(q[j:]+q[:j]) for q in (p,p[::-1]) for j in range(6))
def domain(p):
    d = mask(p)
    for v in bits(U ^ d):
        ns = [i for i,w in enumerate(p) if N[v] & B[w]]
        if len(ns)!=1 and not (len(ns)==2 and ns[1]-ns[0] in (1,5)):
            d |= B[v]
    return d

edge = (0,T.index((4,5,6)))
rep = {}
for p in cycles(U,edge):
    if len(p)==6:
        rep.setdefault(signature(p),p)
reps = sorted(rep.values(),key=lambda p:(domain(p).bit_count(),p))
print("root representatives (zero-based lexicographic triples), g++:",shutil.which("g++"))
print(reps,flush=True)

def rule(clauses):
    tab = {}
    for h in clauses:
        for i in bits(h):
            z = h ^ B[i]
            tab[z] = tab.get(z,0) | B[i]
    @lru_cache(65536)
    def ban(z):
        ans = 0
        sub = z
        while sub:
            ans |= tab.get(sub,0)
            sub = (sub-1) & z
        return ans
    return ban

def p6clauses(p,d):
    root = mask(p)
    ext = d ^ root
    clauses = set()
    for t in range(2,7):
        ban = rule(clauses)
        found = set()
        def visit(s,v,free,z,depth,k):
            opts = free & N[v] & ~ban(z)
            if k == t:
                opts &= root
            if depth-k == 6-t:
                opts &= ext
            if depth == 5:
                opts &= ~((B[s]<<1)-1)
                if opts & root:
                    found.add(z)
                for w in bits(opts & ext):
                    found.add(z | B[w])
                return
            nxt = free & ~N[v]
            for w in bits(opts):
                e = B[w] & ext
                visit(s,w,nxt & ~B[w],z|e,depth+1,k+bool(e))
        for s in bits(ext if t == 6 else d):
            e = B[s] & ext
            visit(s,s,d ^ B[s],e,1,int(bool(e)))
        assert all(h.bit_count()==t for h in found)
        clauses.update(found)
        ban.cache_clear()
    return clauses

for idx,p in enumerate(reps):
    root = mask(p)
    d = domain(p)
    ext = d ^ root
    bad = p6clauses(p,d)
    @lru_cache(65536)
    def valid(z):
        s = z
        while s:
            if s in bad:
                return False
            s = (s-1) & z
        return True
    aux = {}
    pairinfo = []
    with Solver(name="cadical195") as sat:
        for h in bad:
            sat.add_clause([-i-1 for i in bits(h)])
        for i in p:
            sat.add_clause([i+1])
        def witness(z):
            if z not in aux:
                y = n+1+len(aux)
                aux[z] = y
                for i in bits(z):
                    sat.add_clause([-y,i+1])
            return aux[z]
        for i,j in combinations(p,2):
            opts = {mask(q) & ext for q in cycles(d & ~(D[i]|D[j]))}
            opts = {h for h in opts if valid(h)}
            minimal = set()
            for h in sorted(opts,key=int.bit_count):
                s = h
                while s and s not in minimal:
                    s = (s-1)&h
                if s==0 and 0 not in minimal:
                    minimal.add(h)
            pairinfo.append(len(minimal))
            if 0 not in minimal:
                sat.add_clause([witness(h) for h in minimal])
        # Every selected triple must leave some selected vertex undominated.
        for i,j,k in combinations(bits(d),3):
            safe = d & ~(D[i]|D[j]|D[k])
            if not safe & root:
                sat.add_clause([-i-1,-j-1,-k-1]+[w+1 for w in bits(safe)])
        ok = sat.solve()
        model = tuple(i for i in bits(d) if i+1 in set(sat.get_model())) if ok else ()
    print("root",idx,"domain",d.bit_count(),"minimal P6 clauses",
          sorted(Counter(h.bit_count() for h in bad).items()),
          "root-pair witness range",min(pairinfo),max(pairinfo),
          "SAT",ok,"sample",model,"elapsed",round(monotonic()-start,1),flush=True)
    valid.cache_clear()
    if monotonic()-start>235:
        break
```
