```python
from itertools import combinations as C, product, chain
from collections import defaultdict, Counter
from functools import lru_cache
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

AP = ((0,5),(1,5),(1,4),(2,4),(2,3))

# Independent table generation. A new largest vertex f can complete an AP6
# only as a,b,c,d,e,f. For fixed rank of e, greedily take the earliest
# eligible a and b; then keep the largest available rank of c until d occurs.
def completes(w, f):
    if len(w) < 5:
        return False
    for e in range(3):
        stage = 0
        best_c = -1
        have_d = False
        for x in w:
            if stage == 0:
                if x >= f:
                    stage = 1
            elif stage == 1:
                if x >= max(e,f):
                    stage = 2
            else:
                if have_d and x == e:
                    return True
                if best_c >= x:
                    have_d = True
                if x >= e:
                    best_c = max(best_c,x)
    return False

def words(w=()):
    if len(w) == 14:
        yield w
    else:
        for x in range(3):
            if not completes(w,x):
                yield from words(w+(x,))

W = list(words())
wd = sha256("".join("".join(str(x+1) for x in w)+"\n" for w in W).encode()).hexdigest()
assert wd == "3dd9cc8d26be355c8c692e18162db8cfafe4664a8537565e0c53735f224a8b64"
G = defaultdict(list)
for i,w in enumerate(W):
    G[tuple(w.count(t) for t in range(3))].append(i)
print("Independent word-table check:",len(W),wd,[(k,len(v)) for k,v in G.items()],flush=True)

# For each split of a blue AP6, the cross edges form a connected path.
# Thus their left endpoints have one common extreme rank, their right
# endpoints the opposite rank. These are precisely the internal fragments.
patterns = [
    (6, AP, None),
    (2, ((0,1),), 0),                     # left, split 4: c,d
    (4, ((0,3),(1,3),(1,2)), 0),         # left, split 5: b,c,d,e
    (3, ((0,2),(0,1)), 2),               # right, split 2: c,d,e
    (5, ((0,4),(0,3),(1,3),(1,2)), 4)   # right, split 1: b,c,d,e,f
]
templates = [
    [(tuple((v[a],v[b]) for a,b in ed), None if k is None else v[k])
     for v in C(range(14),n)] for n,ed,k in patterns
]

def edge_index(t,s,a,b):
    return 25*{(0,1):0,(1,2):1,(0,2):2}[t,s] + 5*a+b

@lru_cache(None)
def local(idx):
    w = W[idx]
    o = [w[:i].count(t) for i,t in enumerate(w)]
    E, reversed_edges = {}, []
    for i,j in C(range(14),2):
        t,s = w[i],w[j]
        E[i,j] = 1 << edge_index(t,s,o[i],o[j]) if t<s else 0
        if t>s:
            reversed_edges.append(edge_index(s,t,o[j],o[i]))
    H = defaultdict(set)
    for z,template in enumerate(templates):
        for edges,anchor in template:
            if anchor is not None and w[anchor]==1:
                continue
            k = None if anchor is None else (z,w[anchor],o[anchor])
            mask = 0
            for edge in edges:
                mask |= E[edge]
            H[k].add(mask)
    assert 0 not in H[None]
    for k,ms in H.items():
        keep = []
        for m in sorted(ms,key=lambda m:(m.bit_count(),m)):
            if not any((q&m)==q for q in keep):
                keep.append(m)
        H[k] = keep
    return reversed_edges,H

def formula(l,r):
    pool = IDPool()
    V = lambda *k: pool.id(k)
    F = []
    for h,size in enumerate((l,r)):
        inds = G[size]
        sel = {i:V("word",h,i) for i in inds}
        F.append(list(sel.values()))
        F.extend(CardEnc.atmost(list(sel.values()),1,vpool=pool,
                                encoding=EncType.seqcounter).clauses)
        table = defaultdict(list)
        for i in inds:
            reversed_edges,H = local(i)
            cls = {(-V("edge",h,v),) for v in reversed_edges}
            for k,ms in H.items():
                if k is not None and ((k[0]<=2) != (h==0)):
                    continue
                suffix = () if k is None else (V("fragment",h,*k),)
                for m in ms:
                    bits = []
                    while m:
                        low = m & -m
                        bits.append(V("edge",h,low.bit_length()-1))
                        m -= low
                    cls.add(tuple(bits)+suffix)
            for cl in sorted(cls):
                table[cl].append(i)
        supports = defaultdict(list)
        for cl,ix in table.items():
            supports[tuple(ix)].append(cl)
        for ix,cls in supports.items():
            if len(ix)==len(inds):
                F.extend(cls)
            elif min(len(ix),len(cls))<=2:
                F.extend([[-sel[i],*cl] for i in ix for cl in cls])
            else:
                gate = V("support",h,ix)
                F.extend([[-sel[i],gate] for i in ix])
                F.extend([[-gate,*cl] for cl in cls])
        u,m,v = size
        for a,b,c in product(range(u),range(m),range(v)):
            F.append([-V("edge",h,edge_index(0,1,a,b)),
                      -V("edge",h,edge_index(1,2,b,c)),V("path",h,a,c)])
        # In the red reachability poset an antichain of six is a blue K6.
        # A cover of 14 vertices by <=5 chains of length <=3 therefore has
        # >=4 length-three chains. Their endpoints give a size-four matching.
        M = [[V("matching",h,a,c) for c in range(v)] for a in range(u)]
        for a,c in product(range(u),range(v)):
            F.append([-M[a][c],V("path",h,a,c)])
        for row in M+list(zip(*M)):
            F.extend([[-a,-b] for a,b in C(row,2)])
        F.extend(CardEnc.atleast(sum(M,[]),4,vpool=pool,
                                 encoding=EncType.seqcounter).clauses)
    for t in (0,2):
        s = 2-t
        X = lambda a,b: V("cross",t,a,b)
        for a,f in product(range(l[t]),range(r[s])):
            F.append([X(a,f),-V("fragment",1,4,s,f)])
        for a,b in C(range(l[t]),2):
            for f in range(r[s]):
                F.append([X(a,f),X(b,f),-V("fragment",0,2,t,b)])
                for e in range(f):
                    F.append([X(a,f),X(b,f),X(b,e),-V("fragment",1,3,s,e)])
        for a,b,c in C(range(l[t]),3):
            for e,f in C(range(r[s]),2):
                prefix = [X(a,f),X(b,f),X(b,e),X(c,e)]
                F.append(prefix+[-V("fragment",0,1,t,c)])
                F.extend([prefix+[X(c,d)] for d in range(e)])
    for a,c,d,f in product(range(l[0]),range(l[2]),range(r[0]),range(r[2])):
        F.append([-V("path",0,a,c),-V("path",1,d,f),
                  -V("cross",0,a,f),-V("cross",2,c,d)])
    return pool.top,F

# Independent reverse-unit-propagation checker. No SAT solver is called by
# the checker. Ignoring deletions is sound for RUP. Watch positions persist;
# assignments are cleared after each check.
class RUP:
    def __init__(self,n,F):
        self.watches = [[] for _ in range(2*n+1)]
        self.value = bytearray(2*n+1)
        self.units = []
        self.empty = False
        for cl in F:
            self.add(cl)

    def add(self,cl):
        c = list(dict.fromkeys(cl))
        if not c:
            self.empty = True
        elif len(c)==1:
            self.units.append(c[0])
        else:
            self.watches[c[0]].append(c)
            self.watches[c[1]].append(c)

    def check(self,cl):
        if self.empty:
            return True
        val,W = self.value,self.watches
        trail = []
        try:
            for a in chain(self.units,(-x for x in cl)):
                if val[-a]:
                    return True
                if not val[a]:
                    val[a] = 1
                    trail.append(a)
            for a in trail:
                false = -a
                bucket = W[false]
                i = 0
                while i<len(bucket):
                    c = bucket[i]
                    z = 0 if c[0]==false else 1
                    other = c[1-z]
                    if val[other]:
                        i += 1
                        continue
                    for j in range(2,len(c)):
                        if not val[-c[j]]:
                            c[z],c[j] = c[j],c[z]
                            bucket[i] = bucket[-1]
                            bucket.pop()
                            W[c[z]].append(c)
                            break
                    else:
                        if val[-other]:
                            return True
                        val[other] = 1
                        trail.append(other)
                        i += 1
            return False
        finally:
            for a in trail:
                val[a] = 0

def dimacs_line(c):
    return (" ".join(map(str,(*c,0)))+"\n").encode()

manifest = sha256()
total_pairs = total_steps = 0
for l,r in sorted(product(G,repeat=2),key=lambda p:len(G[p[0]])*len(G[p[1]])):
    start = monotonic()
    n,F = formula(l,r)
    fd = sha256(f"p cnf {n} {len(F)}\n".encode())
    for cl in F:
        fd.update(dimacs_line(cl))
    with Solver(name="g4",with_proof=True) as s:
        s.append_formula(F)
        assert s.solve() is False, (l,r,"expected UNSAT")
        proof = s.get_proof()
    ck = RUP(n,F)
    pd = sha256()
    checked = 0
    for line in chain(proof,["0"]):
        z = line.split()
        if not z or z[0]=="d":
            continue
        assert z[-1]=="0"
        cl = tuple(map(int,z[:-1]))
        assert all(1<=abs(x)<=n for x in cl)
        assert ck.check(cl), (l,r,checked,"non-RUP addition",cl)
        pd.update(dimacs_line(cl))
        checked += 1
        if not cl:
            break
        ck.add(cl)
    assert not cl
    pairs = len(G[l])*len(G[r])
    total_pairs += pairs
    total_steps += checked
    manifest.update(f"{l} {r} {pairs} {fd.hexdigest()} {pd.hexdigest()} {checked}\n".encode())
    print("Checked UNSAT",l,r,"pairs",pairs,"vars/clauses",n,len(F),
          "RUP additions including empty",checked,"seconds",round(monotonic()-start,2),
          flush=True)
assert total_pairs==158**2
print("All ordered pairs covered:",total_pairs,"total verified RUP additions:",total_steps,
      "certificate manifest SHA256:",manifest.hexdigest(),flush=True)
```
