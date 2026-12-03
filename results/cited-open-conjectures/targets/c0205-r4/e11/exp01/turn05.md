```python
from itertools import permutations, combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter, defaultdict
from hashlib import sha256
from time import monotonic
import networkx as nx
from pysat.solvers import Glucose4, Minisat22

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def tr(M, n):
    return tuple(sum(1 << r for r, z in enumerate(M) if z >> c & 1) for c in range(n))

def families(h):
    types = {(1,0,(0,)), (0,1,())}
    for size in range(2,9):
        for g in nx.nonisomorphic_trees(size):
            if size + sum(d == 1 for _,d in g.degree()) > 10:
                continue
            col = nx.bipartite.color(g)
            for s in (0,1):
                u = [x for x in g if col[x] == s]
                v = [x for x in g if col[x] != s]
                if max(len(u),len(v)) > 4:
                    continue
                t = min(tuple(sorted(sum(1 << j for j,y in enumerate(p) if g.has_edge(x,y))
                                     for x in u)) for p in permutations(v))
                types.add((len(u),len(v),t))
    for f in combinations_with_replacement(sorted(types),15-h):
        if (sum(a for a,b,t in f),sum(b for a,b,t in f)) != (8,7):
            continue
        H = []; shift = 0
        for a,b,t in f:
            H.extend(z << shift for z in t)
            shift += b
        yield tuple(H), sorted((a,b) for a,b,t in f) == [(2,3),(3,2),(3,2)]

def split(d,z):
    return tuple(tuple(sorted((v for i,v in enumerate(d) if (z >> i & 1) == b),
                              reverse=True)) for b in (1,0))

@lru_cache(None)
def cut_ok(p,q,a,b):
    if a and a[0] > len(q):
        return False
    for s in range(len(p)+1):
        for t in range(len(q)+1):
            if (sum(p[:s]) + sum(q[:t]) >
                sum(min(t,x) for x in a) + sum(min(s+t,x) for x in b)):
                return False
    return True

def half(L,H):
    lo = tuple(5-z.bit_count() for z in L)
    hi = tuple(6-z.bit_count() for z in H)
    ls = [split(lo,z) for z in range(1 << len(lo))]
    out = {}
    for j in range(1,1 << len(hi)):
        hs = split(hi,j); bysize = defaultdict(list)
        for x,key in enumerate(ls):
            if cut_ok(*hs,*key):
                bysize[x.bit_count()].append(x)
        out[j] = bysize
    return out

def formula(H,extra):
    E = [(r,c) for r,z in enumerate(H) for c in bits(z)]
    C = tr(H,7)
    L = [1 << i if i < 4 else 0 for i in range(7)]
    if extra is not None:
        i,j = extra
        L[i] |= 1 << j
    T = tr(L,8)
    A,B = half(L,C),half(T,H)
    conflict = [0]*128
    for x in range(1,128):
        b = x & -x
        conflict[x] = conflict[x-b] | L[b.bit_length()-1]
    gr = {e:defaultdict(set) for e in E}
    union = [0]*256; repeat = [0]*256
    for I in range(1,256):
        b = I & -I; h = H[b.bit_length()-1]
        union[I] = union[I-b] | h
        repeat[I] = repeat[I-b] | (union[I-b] & h)
        for J,xs in A.items():
            z = J & union[I]
            if z.bit_count() != 1 or z & repeat[I]:
                continue
            c = z.bit_length()-1
            r = (I & C[c]).bit_length()-1
            n = 12-I.bit_count()-J.bit_count()
            for s,xx in xs.items():
                yy = B[I].get(n-s)
                if yy:
                    for x in xx:
                        for y in yy:
                            if not conflict[x] & y:
                                gr[r,c][(J,x) if x else (0,0)].add((I,y) if y else (0,0))
    missing = tuple(e for e in E if not gr[e])
    if missing:
        return None,missing
    F = []; top = 0
    def fresh():
        nonlocal top
        top += 1
        return top
    def block(n):
        return [[fresh() for j in range(n)] for i in range(n)]
    a,b = block(7),block(8)
    def bound(v,lo,hi):
        F.extend(list(z) for z in combinations(v,len(v)-lo+1))
        F.extend([-u for u in z] for z in combinations(v,hi+1))
    for M,light,heavy in ((a,L,C),(b,T,H)):
        for row,z in zip(M,light):
            d = 5-z.bit_count()
            bound(row,d,d)
        for col,z in zip(zip(*M),heavy):
            bound(col,6-z.bit_count(),len(col))
    true = fresh(); F.append([true])
    def lex_le(left,right):
        eq = true
        for x,y in zip(left,right):
            F.append([-eq,-x,y])
            nex = fresh()
            F.extend(([-eq,x,y,nex],[-eq,-x,-y,nex]))
            eq = nex
    # Isolated light edges can be permuted as pairs; sort only their A endpoints.
    # Isolated low vertices, on either side, can be permuted independently.
    pairs = [i for i,z in enumerate(L) if z.bit_count()==1 and T[z.bit_length()-1].bit_count()==1]
    for M,group in ((a,pairs),(a,[i for i,z in enumerate(L) if not z]),
                    (b,[j for j,z in enumerate(T) if not z])):
        for i,j in zip(group,group[1:]):
            lex_le(M[i],M[j])
    def makers(M):
        @lru_cache(None)
        def empty(j,x):
            if not x:
                return true
            v = fresh()
            F.extend([-v,-M[i][k]] for i in bits(x) for k in bits(j))
            return v
        return empty
    ea,eb = makers(a),makers(b)
    for e in E:
        selectors = []
        for (j,x),bs in sorted(gr[e].items()):
            v = fresh(); selectors.append(v)
            F.append([-v,ea(j,x)])
            F.append([-v]+[eb(*key) for key in sorted(bs)])
        F.append(selectors)
    return F,None

def checked_proof(F,raw):
    adds = 0; empty = False; hh = sha256()
    with Minisat22(bootstrap_with=F) as checker:
        for line in raw:
            if line.startswith("d"):
                continue
            v = [int(x) for x in line.split()]
            assert v and v[-1] == 0
            c = v[:-1]
            consistent,_ = checker.propagate(assumptions=[-x for x in c])
            assert not consistent, ("not RUP",adds,c)
            checker.add_clause(c)
            hh.update((" ".join(map(str,v))+"\n").encode())
            adds += 1
            if not c:
                empty = True
                break
        if not empty:
            assert not checker.propagate()[0], "no root contradiction"
            hh.update(b"0\n"); adds += 1
    return adds,hh.hexdigest()

F12 = list(families(12)); F13 = list(families(13))
assert (len(F12),len(F13)) == (169,4)
hard = (1,1,3,6,8,24,48,96)
jobs = [("5/13",hard,(4,4))]
jobs += [("planted" if plant else "other 4/12",H,None) for H,plant in F12]
jobs += [("4/13",H,None) for H,_ in F13]
jobs += [("5/13",H,e) for H,_ in F13 for e in ((0,1),(0,4),(4,0),(4,4))
         if (H,e)!=(hard,(4,4))]
counts = defaultdict(Counter); rup = Counter(); unresolved = []
archive = sha256(); start = monotonic()
for idx,(label,H,e) in enumerate(jobs):
    if monotonic()-start > 255:
        unresolved.extend(jobs[idx:])
        break
    F,missing = formula(H,e)
    if F is None:
        counts[label]["local"] += 1
        record = ("local",missing)
    else:
        with Glucose4(bootstrap_with=F,with_proof=True) as solver:
            solver.conf_budget(180000 if idx==0 else 45000)
            res = solver.solve_limited()
            if res is None:
                unresolved.append((label,H,e)); counts[label]["budget"] += 1
                record = ("budget",)
            elif res:
                print("unexpected raw SAT",label,H,e,solver.get_model()[:113],flush=True)
                counts[label]["SAT"] += 1; record = ("SAT",)
            else:
                steps,digest = checked_proof(F,solver.get_proof())
                counts[label]["checked UNSAT"] += 1; rup[label] += steps
                record = ("UNSAT",len(F),steps,digest)
    archive.update((repr((label,H,e,record))+"\n").encode())
    if idx==0 or idx%50==49:
        print("job",idx+1,label,"record",record,"seconds",round(monotonic()-start,1),flush=True)
print("classification",{k:dict(v) for k,v in counts.items()},"RUP additions",dict(rup),
      "SHA256",archive.hexdigest(),"unresolved",unresolved,"seconds",round(monotonic()-start,1))
```
