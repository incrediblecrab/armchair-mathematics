```python
from itertools import combinations
from collections import Counter, defaultdict, deque
from functools import lru_cache
from fractions import Fraction
from math import comb
from time import monotonic
import numpy as np

start = monotonic()
D = 8
E = list(combinations(range(8), 2))
diags = [e for e in E if 1 < e[1]-e[0] < 7]
index = {e:i for i,e in enumerate(diags)}
N = len(diags)
Z = (0,)*5
ONE = {Z:1}
I64 = (1 << 63)-1

def crosses(e,f):
    a,b = e
    c,d = f
    return a<c<b<d or c<a<d<b

compat = [sum(1<<j for j,f in enumerate(diags) if not crosses(e,f)) for e in diags]
faces = [[] for _ in range(6)]
def face(w,mask):
    faces[len(w)].append(w)
    while mask:
        bit = mask & -mask
        mask ^= bit
        i = bit.bit_length()-1
        face(w+(i,), mask & compat[i])
face((), (1<<N)-1)
tri = faces[5]
label = [1]+[sum(len(faces[k])*comb(d-1,k-1) for k in range(1,min(d,5)+1))
             for d in range(1,D+1)]
assert len(tri)==132 and sum(label[:7])==13663 and 132*sum(label[:7])==1803516

G = [tuple(index[tuple(sorted(((s*a+r)%8,(s*b+r)%8)))] for a,b in diags)
     for r in range(8) for s in (1,-1)]
def image(w,g):
    return tuple(sorted(g[i] for i in w))
reps = sorted({min(image(t,g) for g in G) for t in tri})
print("face counts",list(map(len,faces)),"labelled monomials by degree",label,
      "seed orbits",len(reps),flush=True)

def mul(A,B):
    C = defaultdict(int)
    for x,a in A.items():
        for y,b in B.items():
            C[tuple(i+j for i,j in zip(x,y))] += a*b
    return dict(C)

def add(A,B):
    C = A.copy()
    for k,b in B.items():
        C[k] = C.get(k,0)+b
    return C

def deg(e):
    return ((-1)**e[0]+(-1)**e[1])//2

def prepare(t):
    T = [diags[i] for i in t]
    @lru_cache(None)
    def p(e):
        if e not in index:
            return ONE
        if e in T:
            return {tuple(int(f==e) for f in T):1}
        f = next(f for f in T if crosses(e,f))
        a,b,c,d = sorted(e+f)
        v = add(mul(p((a,b)),p((c,d))),mul(p((a,d)),p((b,c))))
        j = T.index(f)
        return {tuple(k-int(i==j) for i,k in enumerate(u)):n for u,n in v.items()}
    for a,b,c,d in combinations(range(8),4):
        assert mul(p((a,c)),p((b,d))) == add(mul(p((a,b)),p((c,d))),mul(p((a,d)),p((b,c))))
    grade = [deg(e) for e in T]
    polys = [p(e) for e in diags]
    assert all(sum(x*y for x,y in zip(u,grade))==deg(e) and n>0
               for e,P in zip(diags,polys) for u,n in P.items())
    pivot = max((i for i in range(5) if grade[i]),
                key=lambda i:sum(max(u[i] for u in P)-min(u[i] for u in P) for P in polys))
    keep = [i for i in range(5) if i!=pivot]
    factors = []
    for P in polys:
        low = tuple(min(u[i] for u in P) for i in keep)
        width = tuple(max(u[i] for u in P)-l for i,l in zip(keep,low))
        terms = [(tuple(u[i]-l for i,l in zip(keep,low)),v) for u,v in P.items()]
        assert len({k for k,v in terms})==len(P)
        factors.append((low,width,terms))
    mass = max(sum(P.values()) for P in polys)
    assert mass**D <= I64
    stab = [g for g in G if image(t,g)==t]
    return t,grade,pivot,keep,factors,stab,mass

plans = [prepare(t) for t in reps]
assert sum(16//len(p[5]) for p in plans)==132
print("all 70 Ptolemy identities passed in each representative; seed orbit sizes",
      [16//len(p[5]) for p in plans],flush=True)

def independent(t,w,j,fixed):
    import sympy as sp
    from math import prod
    goal = set(w)
    Q = deque([t])
    parent = {t:None}
    while Q:
        u = Q.popleft()
        if goal.issubset(u):
            break
        for v in tri:
            if v not in parent and len(set(u)&set(v))==4:
                parent[v] = u
                Q.append(v)
    end = u
    path = []
    while parent[u] is not None:
        v = parent[u]
        path.append((next(iter(set(v)-set(u))),next(iter(set(u)-set(v)))))
        u = v
    x = sp.symbols("x0:5")
    val = {e:sp.Integer(1) for e in E if e not in index}
    val.update({diags[i]:x[k] for k,i in enumerate(t)})
    for old,new in reversed(path):
        a,b,c,d = sorted(diags[old]+diags[new])
        val[diags[new]] = sp.cancel((val[a,b]*val[c,d]+val[a,d]*val[b,c])/val[diags[old]])
    P = ONE
    for i in w:
        num,den = sp.fraction(sp.cancel(val[diags[i]]))
        [(denexp,denval)] = sp.Poly(den,*x).terms()
        factor = {}
        for u,c in sp.Poly(num,*x).terms():
            assert c % denval == 0
            factor[tuple(a-b for a,b in zip(u,denexp))] = int(c/denval)
        P = mul(P,factor)
    row = {u[j]:v for u,v in P.items() if all(a is None or a==b for a,b in zip(fixed,u))}
    print("mutation path",[(diags[a],diags[b]) for a,b in reversed(path)],
          "contrasting seed",[diags[i] for i in end],"independent row",sorted(row.items()),flush=True)
    return row

# Stats are unweighted counts over distinct residual representatives.
stats = defaultdict(lambda:[0,0,0,0])   # polynomials, nonempty slices, positive triples, equalities
best = defaultdict(Fraction)
witness = {}
covered = [0]*(D+1)
covered_mixed = [0]*(D+1)

def run(plan,first,last):
    t,grade,pivot,keep,factors,stab,mass = plan
    seedmask = sum(1<<i for i in t)
    smult = 16//len(stab)
    active = [(a,i) for a,i in enumerate(keep) if not grade[i]]
    def visit(w,mask,seedok,images,A,lo,weight):
        d = len(w)
        mixed = len(set(w))>=3
        key = d,mixed
        if d>=first:
            k = seedok.bit_count()
            for h in range(D-d+1):
                ways = (comb(k+h-1,h) if k else int(h==0))*smult*images
                covered[d+h] += ways
                if mixed:
                    covered_mixed[d+h] += ways
            st = stats[key]
            st[0] += 1
            nz = int(np.count_nonzero(A))
            st[1] += (5-len(active))*nz  # nonzero grading forces singleton slices
            for ax,j in active:
                v = np.moveaxis(A,ax,-1)
                if v.shape[-1]==1:
                    st[1] += nz
                    continue
                H = v!=0
                rows = int(np.count_nonzero(H.any(axis=-1)))
                st[1] += rows
                if v.shape[-1]<3:
                    continue
                runs = int(np.count_nonzero(H[...,0])+np.count_nonzero(H[...,1:] & ~H[...,:-1]))
                delta = v[...,1:]-v[...,:-1]
                valleys = np.logical_or.accumulate(delta<0,axis=-1) & (delta>0)
                V = v if mass**(2*d)<=I64 or int(v.max())**2<=I64 else v.astype(object)
                lr = V[...,:-2]*V[...,2:]
                cc = V[...,1:-1]**2
                bad = lr>cc
                def describe(outer):
                    fixed = [None]*5
                    for a,b in zip((b for b in range(4) if b!=ax),outer):
                        fixed[keep[a]] = lo[a]+int(b)
                    fixed[pivot] = (weight-sum(grade[i]*(fixed[i] or 0) for i in keep))//grade[pivot]
                    row = {lo[ax]+q:int(c) for q,c in enumerate(v[outer]) if c}
                    return fixed,row
                if runs!=rows or valleys.any() or bad.any():
                    if runs!=rows:
                        rr = H[...,0].astype(int)+(H[...,1:] & ~H[...,:-1]).sum(axis=-1)
                        outer = tuple(np.argwhere(rr>1)[0])
                    elif valleys.any():
                        outer = tuple(np.argwhere(valleys)[0][:-1])
                    else:
                        outer = tuple(np.argwhere(bad)[0][:-1])
                    fixed,row = describe(outer)
                    print("FAIL seed",[diags[i] for i in t],"factors",[diags[i] for i in w],
                          "direction",j+1,"fixed",fixed,"occupied row",sorted(row.items()),flush=True)
                    assert independent(t,w,j,fixed)==row
                    raise SystemExit
                positive = lr!=0
                nt = int(np.count_nonzero(positive))
                st[2] += nt
                if not nt:
                    continue
                st[3] += int(np.count_nonzero(positive & (lr==cc)))
                b = best[key]
                if mass**(2*d)*b.denominator>I64 and int(v.max())**2*b.denominator>I64:
                    lr,cc = lr.astype(object),cc.astype(object)
                better = lr*b.denominator > cc*b.numerator
                if better.any():
                    for where in np.argwhere(better):
                        z = tuple(where)
                        r = Fraction(int(lr[z]),int(cc[z]))
                        if r>best[key]:
                            best[key] = r
                            fixed,row = describe(z[:-1])
                            witness[key] = ([diags[i] for i in t],[diags[i] for i in w],
                                            j+1,fixed,lo[ax]+int(z[-1])+1,sorted(row.items()))
        if d==last:
            return
        while mask:
            bit = mask & -mask
            i = bit.bit_length()-1
            ww = w+(i,)
            orbit = {image(ww,g) for g in stab}
            if ww==min(orbit):
                low,width,terms = factors[i]
                B = np.zeros(tuple(n+b for n,b in zip(A.shape,width)), dtype=np.int64)
                for off,c in terms:
                    sl = tuple(slice(k,k+n) for k,n in zip(off,A.shape))
                    B[sl] += A if c==1 else c*A
                visit(ww,mask&compat[i],seedok&compat[i],len(orbit),B,
                      tuple(a+b for a,b in zip(lo,low)),weight+deg(diags[i]))
            mask ^= bit
    # Every prefix of a lexicographically minimal sorted multiset is minimal:
    # a smaller transformed prefix would also make the transformed full word smaller.
    visit((),((1<<N)-1)^seedmask,seedmask,1,np.ones((1,1,1,1),dtype=np.int64),(0,)*4,0)

for first,last in [(0,6),(7,7),(8,8)]:
    for s,plan in enumerate(plans):
        run(plan,first,last)
        if (s+1)%4==0:
            print("stage",last,"seeds",s+1,"/",len(plans),"seconds",round(monotonic()-start,1),flush=True)
    assert covered[:last+1]==[132*m for m in label[:last+1]]
    print("COMPLETE through",last,"labelled pairs",sum(covered[:last+1]),
          "of which >=3 distinct nonseed factors",sum(covered_mixed[:last+1]),flush=True)
    for d in range(first,last+1):
        for mixed in (False,True):
            key = d,mixed
            if stats[key][0]:
                print("degree",d,"mixed" if mixed else "<3 nonseed","[cases,rows,triples,equalities]",
                      stats[key],"max LR/C^2",str(best[key]) if stats[key][2] else "-",flush=True)
    if (last,True) in witness:
        print("mixed maximizing example (seed, factors, 1-based direction, fixed, center q, row):",
              witness[last,True],flush=True)
```


