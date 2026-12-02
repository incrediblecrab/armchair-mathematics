```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random
from time import monotonic
from pysat.solvers import Minisat22, Glucose3

def octa(f,n):
    return [t for t in product(*[(v,n+i) for i,v in enumerate(f)]) if t!=f]

def adj(n,F):
    A = [set() for _ in range(n)]
    for f in F:
        for i,j in combinations(f,2):
            assert i!=j
            A[i].add(j)
            A[j].add(i)
    return A

def hall(A,n):
    U = set(range(n))
    slots = []
    for ns in A[:n]:
        slots.extend([ns&U]*max(0,min(3,len(ns))-len(ns-U)))
    owners = {}
    def aug(i,seen):
        for v in slots[i]:
            if v not in seen:
                seen.add(v)
                if v not in owners or aug(owners[v],seen):
                    owners[v]=i
                    return True
        return False
    return sum(not aug(i,set()) for i in range(len(slots)))

def sample(seed,p):
    rng = Random(99173*seed+193*p)
    while True:
        L = rng.choice((3,4,5,6,7))
        n = L+1
        top,bot,F = [0],[0],[]
        for i in range(L):
            t = rng.randrange(3) if seed%5 else 0
            if t:
                F.append((i,n,i+1))
                (top if t==1 else bot).append(n)
                n += 1
            top.append(i+1)
            bot.append(i+1)
        if F and seed%2:
            f = F.pop(rng.randrange(len(F)))
            F.extend(octa(f,n))
            n += 3
        contour = top+bot[-2:0:-1]
        if len(contour)<p:
            continue
        cut = rng.randrange(len(contour))
        walk = contour[cut:]+contour[:cut]+[contour[cut]]
        for _ in range(24):
            e = rng.randrange(min(4,len(walk)-p))
            rimpart = walk[:e+1]
            if len(set(rimpart))!=len(rimpart):
                continue
            trail = walk[e:]
            split = [0,*sorted(rng.sample(range(1,len(trail)-1),p-1)),len(trail)-1]
            runs = [trail[i:j+1] for i,j in zip(split,split[1:])]
            if any(len(set(t))!=len(t) for t in runs):
                continue
            pinches = [(a,b) for a,b in combinations(range(p),2)
                       if 3<=b-a<=p-2 and set(runs[a]).isdisjoint(runs[b])]
            if not pinches:
                continue
            a,b = rng.choice(pinches)
            tips = [n+(i if i<b else a if i==b else i-1) for i in range(p)]
            bare = F.copy()
            for i,t in enumerate(runs):
                bare.extend((x,y,tips[i]) for x,y in zip(t,t[1:]))
                if i:
                    bare.append((t[0],tips[i-1],tips[i]))
            return n,bare,tips,rimpart,a,b

@lru_cache(None)
def dissections(f):
    if len(f)==2:
        return ((),)
    D = []
    for k in range(1,len(f)-1):
        for mids in combinations(range(1,len(f)-1),k):
            idx = (0,*mids,len(f)-1)
            cell = tuple(f[i] for i in idx)
            for sub in product(*(dissections(f[a:b+1]) for a,b in zip(idx,idx[1:]))):
                D.append((cell,)+sum(sub,()))
    return tuple(D)

def good(w,d):
    return all(all(w[f[i-1]]!=w[v] for i,v in enumerate(f))
               and len({w[v] for v in f})<=3 for f in d)

@lru_cache(None)
def boundary(p,a,b):
    def grow(w):
        i = len(w)
        if i==p:
            yield w
        else:
            for c in ((w[a],) if i==b else range(min(3,max(w)+1)+1)):
                if c!=w[-1]:
                    yield from grow(w+(c,))
    W = tuple(grow((0,1)))
    allw = (1<<len(W))-1
    inner,outer = tuple(range(a,b)),(*range(a+1),*range(b+1,p+1))
    inside = [(sum(1<<j for j,w in enumerate(W) if good(w,d)),d)
              for d in dissections(inner)]
    outside = [(sum(1<<j for j,w in enumerate(W) if any(good(w+(q,),d)
                 for q in range(4))),d) for d in dissections(outer)]
    pairs = [(x&y,d,f) for x,d in inside for y,f in outside]
    assert all(t for t,_,_ in pairs)
    hub = sum(1<<j for j,w in enumerate(W) if len(set(w))<=3)
    sep = {(i,j):sum(1<<h for h,w in enumerate(W) if w[i]!=w[j])
           for i,j in combinations(range(p),2)}
    aux = set()
    for d in dissections(tuple(range(p))):
        if all(len(f)==3 for f in d):
            mask = allw
            for f in d:
                for i,j in combinations(f,2):
                    mask &= sep[i,j]
            if mask:
                aux.add(mask)
    return W,allw,hub,tuple(set(sep.values())-{0}),tuple(aux),pairs

def independent_unsat(A,graph):
    import base64,zlib
    from pysat.formula import CNF
    cnf = CNF()
    for v,ns in enumerate(A):
        a,b,c = 3*v+1,3*v+2,3*v+3
        for i,j,k in product(range(2),repeat=3):
            if k!=(i^j):
                cnf.append([(-a if i else a),(-b if j else b),(-c if k else c)])
        if len(ns)>=3:
            for t in (1,2,3):
                cnf.append([3*w+t for w in sorted(ns)])
                cnf.append([-(3*w+t) for w in sorted(ns)])
        elif len(ns)==2:
            for i,j in product(range(2),repeat=2):
                cnf.append([lit for w in sorted(ns) for lit in (
                    -(3*w+1) if i else 3*w+1, -(3*w+2) if j else 3*w+2)])
    with Glucose3(bootstrap_with=cnf.clauses,with_proof=True) as s:
        if s.solve():
            raise AssertionError(("boundary rejection disproved by full-neighborhood SAT",graph))
        proof = "\n".join(s.get_proof())+"\n"
    pack = lambda t: base64.b85encode(zlib.compress(t.encode())).decode()
    print("INDEPENDENT_UNSAT",graph,"DIMACS_ZLIB_B85",pack(cnf.to_dimacs()),
          "DRUP_ZLIB_B85",pack(proof),flush=True)
    raise SystemExit

def check(seed,p):
    n,bare,tips,rimpart,a,b = sample(seed,p)
    q = n+p-1
    N = adj(q,bare)
    h = hall(N,n)
    st = Counter(constructed=1)
    if not h:
        return st,None,None
    W,allw,hub,sep,aux,pairs = boundary(p,a,b)
    st.update(hall=1,words=len(W))
    x = lambda v,c: 1+4*v+c
    C = []
    for v,ns in enumerate(N):
        C.append([x(v,c) for c in range(4)])
        C.extend([-x(v,s),-x(v,t)] for s,t in combinations(range(4),2))
        if v<n:
            for S in combinations(range(4),min(3,len(ns))-1):
                C.append([x(u,c) for u in ns for c in range(4) if c not in S])
    lang,models = 0,{}
    with Minisat22(bootstrap_with=C) as s:
        for i,w in enumerate(W):
            if s.solve(assumptions=[x(t,c) for t,c in zip(tips,w)]):
                pos = set(s.get_model())
                c = [next(j for j in range(4) if x(v,j) in pos) for v in range(q)]
                assert tuple(c[v] for v in tips)==w
                assert all(len({c[u] for u in ns})>=min(3,len(ns)) for ns in N[:n])
                models[i] = c
                lang |= 1<<i
    st["rejected_words"] = len(W)-lang.bit_count()
    if lang==allw:
        kind = "every_word"
    elif not hub&~lang:
        kind = "hub"
    elif any(not t&~lang for t in sep):
        kind = "one_edge"
    elif any(not t&~lang for t in aux):
        kind = "triangulation"
    else:
        kind = "no_aux_certificate"
    st[kind] += 1
    t,d,f = min(pairs,key=lambda z:(z[0]&lang).bit_count())
    available = t&lang
    if available:
        j = (available&-available).bit_length()-1
        w = W[j]
        c = models[j].copy()
        c.append(next(i for i in range(4) if good(w+(i,),f)))
    marked = []
    order = q+1
    public = tips+[q]
    for cell in d+f:
        face = tuple(public[v] for v in cell)
        if len(face)==3:
            marked.append(face)
        else:
            marked.extend((face[i-1],v,order) for i,v in enumerate(face))
            if available:
                c.append(min(set(range(4))-{c[u] for u in face}))
            order += 1
    while order<24:
        face = marked.pop()
        marked.extend(octa(face,order))
        if available:
            c.extend(c[v] for v in face)
        order += 3
    rim = [*rimpart,tips[0],q,tips[-1]]
    graph = dict(seed=seed,p=p,U=list(range(n)),rim=rim,bare=bare,marked=marked)
    assert {v for face in marked for v in face}==set(range(n,order))
    full = bare.copy()
    for z,face in enumerate(marked,order):
        if available:
            col = {c[v] for v in face}
            assert len(col)==3 and len(c)==z
            c.append(6-sum(col))
        full.extend((face[i-1],v,z) for i,v in enumerate(face))
    edges = Counter(tuple(sorted(e)) for face in full for e in combinations(face,2))
    assert {e for e,k in edges.items() if k==1}=={
        tuple(sorted((rim[i-1],v))) for i,v in enumerate(rim)}
    nn = order+len(marked)
    assert set(edges.values())=={1,2} and len(full)==2*nn-len(rim)-2
    A = adj(nn,full)
    if not available:
        independent_unsat(A,graph)
    assert all(len({c[u] for u in ns})>=min(3,len(ns)) for ns in A)
    st.update(cap_pairs=len(pairs),full_verified=1)
    ex = None if kind=="every_word" else (kind,seed,p,a,b,h,st["rejected_words"])
    return st,h,ex

start = monotonic()
tot,hist,examples = Counter(),Counter(),{}
for seed in range(400):
    for p in (5,6,7,8):
        s,h,ex = check(seed,p)
        tot.update(s)
        if h:
            hist[h] += 1
        if ex:
            examples.setdefault(ex[0],ex)
    if (seed+1)%50==0:
        print("SEEDS",seed+1,"COUNTS",dict(tot),flush=True)
    if monotonic()-start>205:
        break
print("TOTAL_SEEDS",seed+1,"TOTAL",dict(tot),"DEFICITS",sorted(hist.items()),
      "NONUNIVERSAL_EXAMPLES",examples)
```
