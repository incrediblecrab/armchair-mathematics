```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random
from time import monotonic
from pysat.solvers import Minisat22

# Follow up the alternating four-ear obstruction. Allow teeth to be absent,
# adjacent teeth to share a public vertex, and several interior hubs to
# compete for the same private rim colors. There is one gap in the collar,
# so a private vertex remains on the final, quadrilateral outer face.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def adj(n,F):
    A = [set() for _ in range(n)]
    for f in F:
        for i,j in combinations(f,2):
            A[i].add(j)
            A[j].add(i)
    return A

def octa(f,n):
    return [t for t in product(*[(v,n+i) for i,v in enumerate(f)]) if t!=f]

@lru_cache(None)
def dissections(a,b):
    if b==a+1:
        return ((),)
    ds = []
    for k in range(1,b-a):
        for mid in combinations(range(a+1,b),k):
            cell = (a,*mid,b)
            for sub in product(*(dissections(i,j) for i,j in zip(cell,cell[1:]))):
                ds.append((cell,)+sum(sub,()))
    return tuple(ds)

def words(k):
    def grow(w):
        if len(w)==k:
            yield w
        else:
            for c in range(min(3,max(w)+1)+1):
                if c!=w[-1]:
                    yield from grow(w+(c,))
    return list(grow((0,1)))

@lru_cache(None)
def exteriors(k):
    W = words(k)
    caps = []
    for d in dissections(0,k):
        lang = 0
        for j,w in enumerate(W):
            for q in range(4):
                t = w+(q,)
                if all(all(t[f[i-1]]!=t[v] for i,v in enumerate(f))
                       and len({t[v] for v in f})<=3 for f in d):
                    lang |= 1<<j
                    break
        assert lang
        caps.append((lang,d))
    return W,sorted(caps,key=lambda c:c[0].bit_count())

def core(m,k,seed):
    rng = Random(17471*m+1699*k+seed)
    if seed%3==0:
        cells = (tuple(range(m)),)
    elif seed%3==1:
        j = rng.randrange(2,m-1)
        cells = (tuple(range(j+1)), (0,*range(j,m)))
    else:
        cells = rng.choice(dissections(0,m-1))
    F = []
    n = m
    for cell in cells:
        F.extend((cell[i-1],v,n) for i,v in enumerate(cell))
        n += 1
    for _ in range(seed%4):
        f = F.pop(rng.randrange(len(F)))
        F.extend(octa(f,n))
        n += 3
    cuts = set(rng.sample(range(1,m),k-1))
    groups = [sum(t<=i for t in cuts) for i in range(m)]
    collar = [(i,(i+1)%m,n+groups[i]) for i in range(m)]
    wedges = [(i,n+groups[i-1],n+groups[i]) for i in cuts]
    return n,F+wedges,collar

def hall(A,U):
    slots = []
    for v in U:
        ns = A[v]
        slots.extend([ns&U]*max(0,min(3,len(ns))-len(ns-U)))
    own = {}
    def aug(i,seen):
        for v in slots[i]:
            if v not in seen:
                seen.add(v)
                if v not in own or aug(own[v],seen):
                    own[v]=i
                    return True
        return False
    return sum(not aug(i,set()) for i in range(len(slots)))

def test(m,k,seed):
    W,caps = exteriors(k)
    n,F,T = core(m,k,seed)
    A = adj(n+k,F+T)
    x = lambda v,c: 1+4*v+c
    y = [1+4*(n+k)+i for i in range(m)]
    cnf = []
    for v,ns in enumerate(A):
        cnf.append([x(v,c) for c in range(4)])
        cnf.extend([-x(v,a),-x(v,b)] for a,b in combinations(range(4),2))
        if v<n:
            exempt = [y[v-1],y[v]] if v<m else []
            cnf.extend(exempt+[x(u,c) for u in ns for c in range(4) if c not in S]
                       for S in combinations(range(4),min(3,len(ns))-1))
    for i,f in enumerate(T):
        cnf.extend([-y[i],-x(u,c),-x(v,c)] for u,v in combinations(f,2) for c in range(4))
    # y selects a degree-three private tooth, not an exterior face mark.
    # A selected tooth with rainbow neighbors supplies their missing color.
    M = 1<<m
    ALL = (1<<M)-1
    present = [sum(1<<j for j in range(M) if j>>i&1) for i in range(m)]
    rows = []
    languages = [0]*M
    st,dh = Counter(),Counter()
    example = None
    with Minisat22(bootstrap_with=cnf) as s:
        for wi,w in enumerate(W):
            assumptions = [x(n+i,c) for i,c in enumerate(w)]
            pending,success,wits = ALL,0,[]
            while pending:
                J = (pending&-pending).bit_length()-1
                signs = [lit if J>>i&1 else -lit for i,lit in enumerate(y)]
                if s.solve(assumptions=assumptions+signs):
                    pos = set(s.get_model())
                    c = tuple(next(t for t in range(4) if x(v,t) in pos) for v in range(n+k))
                    assert c[n:]==w
                    valid = ALL
                    for i,f in enumerate(T):
                        if len({c[v] for v in f})<3:
                            valid &= ~present[i]
                    for v in range(n):
                        if len({c[u] for u in A[v]})<min(3,len(A[v])):
                            assert v<m
                            valid &= present[v-1]|present[v]
                    success |= valid
                    wits.append((valid,c))
                else:
                    corelits = set(s.get_core())
                    valid = ALL
                    for i,lit in enumerate(y):
                        if lit in corelits:
                            valid &= present[i]
                        elif -lit in corelits:
                            valid &= ~present[i]
                assert valid>>J&1
                pending &= ~valid
            rows.append(wits)
            for J in bits(success):
                languages[J] |= 1<<wi

    for J,lang in enumerate(languages):
        bare = F.copy()
        tooth = []
        for i,f in enumerate(T):
            if J>>i&1:
                z = n+k+len(tooth)
                bare.extend((f[t-1],v,z) for t,v in enumerate(f))
                tooth.append(f)
            else:
                bare.append(f)
        nn = n+k+len(tooth)
        U = set(range(n))|set(range(n+k,nn))
        h = hall(adj(nn,bare),U)
        st["masks"] += 1
        if not h:
            continue
        st["hall"] += 1
        dh[h] += 1
        st["profile_tests"] += len(W)
        st["profile_rejections"] += len(W)-lang.bit_count()
        st["nonuniversal"] += lang.bit_count()!=len(W)
        # A cap language contained in lang is stronger than intersection:
        # insert that auxiliary cap on the vacated side of the public path,
        # four-color the resulting planar graph, discard it and extend.
        if any(not t&~lang for t,d in caps):
            st["universal_cap"] += 1
        else:
            st["no_universal_cap"] += 1
            if example is None:
                example = (m,k,seed,J,h,["".join(map(str,w)) for i,w in enumerate(W) if not lang>>i&1])
        fail = next(((t,d) for t,d in caps if not t&lang),None)
        t,d = fail or caps[0]
        j = next(bits(t&lang),None)
        if j is not None:
            c = list(next(c for valid,c in rows[j] if valid>>J&1))
            for f in tooth:
                C = {c[v] for v in f}
                assert len(C)==3
                c.append(6-sum(C))
            w = W[j]
            qq = next(q for q in range(4) if all(
                all((w+(q,))[f[i-1]]!=(w+(q,))[v] for i,v in enumerate(f))
                and len({(w+(q,))[v] for v in f})<=3 for f in d))
            c.append(qq)
        marked = []
        public = [*range(n,n+k),nn]
        order = nn+1
        for cell in d:
            f = tuple(public[v] for v in cell)
            if len(f)==3:
                marked.append(f)
            else:
                marked.extend((f[i-1],v,order) for i,v in enumerate(f))
                if j is not None:
                    c.append(min(set(range(4))-{c[v] for v in f}))
                order += 1
        for _ in range(3):
            f = marked.pop()
            marked.extend(octa(f,order))
            order += 3
            if j is not None:
                c.extend(c[v] for v in f)
        if fail:
            print("CANDIDATE",dict(U=sorted(U),base_order=order,bare=bare,marked=marked,
                  outer=(0,n,nn,n+k-1)),flush=True)
            raise SystemExit
        st["cap_intersections"] += len(caps)
        assert set(range(order))-{v for f in marked for v in f}==U
        full = bare.copy()
        for f in marked:
            C = {c[v] for v in f}
            assert len(C)==3
            z = len(c)
            c.append(6-sum(C))
            full.extend((f[i-1],v,z) for i,v in enumerate(f))
        ec = Counter(tuple(sorted(e)) for f in full for e in combinations(f,2))
        rim = (0,n,nn,n+k-1)
        assert {e for e,a in ec.items() if a==1}=={
            tuple(sorted((rim[i-1],v))) for i,v in enumerate(rim)}
        assert set(ec.values())=={1,2}
        assert all(len({c[u] for u in ns})>=min(3,len(ns)) for ns in adj(len(c),full))
        st["full_verified"] += 1
    return st,dh,example

start = monotonic()
tot,hist = Counter(),Counter()
first = None
done = []
for m in range(4,10):
    for k in range(4,min(6,m)+1):
        block = Counter()
        for seed in range(9):
            s,h,e = test(m,k,seed)
            tot.update(s)
            hist.update(h)
            block.update(s)
            done.append((m,k,seed))
            first = first or e
            if monotonic()-start>190:
                break
        print("m k seeds",m,k,seed+1,dict(block),flush=True)
        if monotonic()-start>190:
            break
    if monotonic()-start>190:
        break
print("TOTAL",len(done),dict(tot),"DEFICITS",sorted(hist.items()),
      "FIRST_WITHOUT_UNIVERSAL_CAP",first)
```
