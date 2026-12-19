```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from time import monotonic

I = bytes(range(16))
edges = list(combinations(I, 2))
def perm(*cs):
    p = bytearray(I)
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i] = j
    return bytes(p)
T = [perm(e) for e in edges]
def mul(p,q):
    return bytes(q[i] for i in p)
def inv(p):
    u = bytearray(16)
    for i,j in enumerate(p):
        u[j] = i
    return bytes(u)
def cyc(p):
    seen = 0
    out = []
    for i in I:
        if seen>>i & 1:
            continue
        c = []
        while not (seen>>i & 1):
            c.append(i)
            seen |= 1<<i
            i = p[i]
        if len(c)>1:
            out.append(tuple(c))
    return tuple(sorted(out,key=lambda a:(-len(a),a)))
def typ(p):
    return tuple(map(len,cyc(p)))
def dist(p,q):
    return sum(i!=j for i,j in zip(p,q))
def ball(p):
    a = bytearray(p)
    for i,j in edges:
        a[i],a[j] = a[j],a[i]
        yield bytes(a)
        a[i],a[j] = a[j],a[i]
def supported_blocks(A,B):
    for a in permutations(A):
        for b in permutations(B):
            p = bytearray(I)
            for i,j in zip(A+B,a+b):
                p[i] = j
            yield bytes(p)

pre = {(4,2),(3,2,2)}
cheap = {(5,), (3,3)}
q0 = perm((0,1,2,3,4))
q1 = perm((0,1,2,3),(4,5))

def test(q,b):
    ti = monotonic()
    roots = (I,q)
    qi = inv(q)
    def rel(p,r):
        return p if r==0 else mul(p,qi)
    def act(p,r):
        return p if r==0 else mul(p,q)
    cols = {I,q}
    # These are trial column domains, not restrictions valid for proving UNSAT.
    for r in range(2):
        domains = [
            ((0,1,2,3), (4,5,6,7) if r==0 else (4,5,8,9)),
            ((0,1,2,3),(4,5,6,7)),
            ((8,9,10,11),(12,13,14,15))]
        for A,B in domains:
            cols.update(act(x,r) for x in supported_blocks(A,B) if typ(x) in pre)
    # Two oriented layers through the pins and one through the movable block.
    # Require all 78 rows, not just those supported on the small domains.
    layers = [(0,1,2),(0,2,1),(8,9,10)]
    target = {}
    four = [(0,1,2,3),(0,2,1,3),(8,9,10,11)]
    for r in range(2):
        for a in layers:
            for e in edges:
                if set(a).isdisjoint(e):
                    target[act(perm(a,e),r)] = 1
        for c in four:
            target[act(perm(c),r)] = 1
    for s in target:
        for x in ball(s):
            ts = (typ(x),typ(rel(x,1)))
            if any(k in cheap for k in ts) and all(k not in pre for k in ts):
                cols.add(x)
    cols = sorted(x for x in cols if all(x==p or dist(x,p)>=5 for p in roots))
    vid = {x:i+1 for i,x in enumerate(cols)}
    pool = IDPool(start_from=len(cols)+1)
    so = Solver(name='g4')
    def amo(v):
        if len(v)>1:
            so.append_formula(CardEnc.atmost(v,1,vpool=pool,
                         encoding=EncType.seqcounter).clauses)
    def modulo(v,m):
        # Forward transitions suffice: the actual residue path is forced
        # from start 0; final nonzero residues are forbidden.
        if not v: return
        prev = {0:None}
        for i,x in enumerate(v):
            after = {s:pool.id() for s in range(min(m,i+2))}
            for s,z in prev.items():
                prefix = [] if z is None else [-z]
                so.add_clause(prefix+[x,after[s]])
                so.add_clause(prefix+[-x,after[(s+1)%m]])
            prev = after
        for s,z in prev.items():
            if s: so.add_clause([-z])
    for p in roots:
        so.add_clause([vid[p]])
    for s in target:
        v = [vid[x] for x in ball(s) if x in vid]
        so.add_clause(v)
        amo(v)
    for r in range(2):
        face = defaultdict(list)
        paircent = []
        for x in cols:
            z = rel(x,r)
            tz = typ(z)
            if tz not in pre: continue
            if tz==(3,2,2):
                paircent.append(vid[x])
            for s in ball(z):
                m = cyc(s)
                if tuple(map(len,m))==(2,2,2):
                    face[m].append(vid[x])
        # Ensure this is a genuine pairing/cut experiment at each root.
        so.add_clause(paircent)
        cut = defaultdict(list)
        for m,v in sorted(face.items()):
            h = pool.id()
            so.add_clause([-h]+v)
            for x in v: so.add_clause([-x,h])
            amo(v)
            for j in range(3):
                for f in combinations(m,j): cut[f].append(h)
        for f,v in cut.items(): modulo(v,4-len(f))
        print("branch",b,"root",r,"pre faces",len(face),"active cuts",
              sorted(Counter(map(len,cut)).items()),flush=True)
    print("domain",len(cols),"distinct required rows",len(target),
          "SAT vars",pool.top,"build",round(monotonic()-ti,2),flush=True)
    # Global Hamming conflicts are separated exactly using the original 120
    # transposition products, not just products landing in target.
    hardrows = set(target)
    for rnd in range(150):
        if monotonic()-ti>108:
            print("branch time budget",b,flush=True)
            break
        so.conf_budget(18000)
        ans = so.solve_limited()
        if ans is not True:
            print("branch",b,"restricted-domain solver",ans,"round",rnd,
                  "not an unrestricted exclusion",flush=True)
            break
        model = {x for x in so.get_model() if 0<x<=len(cols)}
        C = [cols[x-1] for x in sorted(model)]
        seen,dup = set(),set()
        for x in C:
            for s in ball(x):
                if s in seen: dup.add(s)
                seen.add(s)
        if rnd in (0,1,5,15) or not dup:
            print("branch",b,"round",rnd,"selected",len(C),"collision rows",
                  len(dup),"seconds",round(monotonic()-ti,1),flush=True)
        if dup:
            assert not (dup & hardrows)
            for s in sorted(dup):
                amo([vid[x] for x in ball(s) if x in vid])
            hardrows |= dup
            continue
        assert set(target)<=seen and len(seen)==120*len(C)
        for r in range(2):
            sub = [rel(x,r) for x in C]
            m3 = [cyc(s) for x in sub if typ(x) in pre for s in ball(x)
                  if typ(s)==(2,2,2)]
            assert len(m3)==len(set(m3))
            for j,base in enumerate((120120,3003,66)):
                h = Counter(f for m in m3 for f in combinations(m,j))
                assert base%(4-j)==0 and all((base-z)%(4-j)==0 for z in h.values())
                print("root",r,"j",j,"pre-hit histogram",
                      sorted(Counter(h.values()).items()),flush=True)
            for a in layers:
                cnt = Counter()
                for e in edges:
                    if not set(a).isdisjoint(e): continue
                    s = act(perm(a,e),r)
                    owners = [x for x in ball(s) if x in vid and vid[x] in model]
                    assert len(owners)==1
                    cnt[typ(rel(owners[0],r))]+=1
                print("layer",r,a,sorted(cnt.items()),flush=True)
        import hashlib
        print("verified products",len(seen),"sorted column SHA256",
              hashlib.sha256(b''.join(sorted(C))).hexdigest(),flush=True)
        break
    so.delete()
for b,q in enumerate((q0,q1)):
    test(q,b)
```
