```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# One moment per orbit of subsets of a square or a four-neighbor star.
# Moments identify overlap marginals without identifying colors within an orbit.
def experiment(profile, R):
    sizes = [s for s,k in enumerate(profile,1) for _ in range(k)]
    rows, ds, offset = [], [], 0
    for s in sizes:
        rows.append(((1 << s)-1) << offset)
        ds.extend(1 << j for j in range(offset,offset+s))
        offset += s

    @lru_cache(maxsize=200000)
    def orbit(v,D):
        # Stabilizer invariant of a marked center: in each row, record the
        # row size, occupied count, marked occupied and marked unoccupied.
        return tuple(sorted((s<<6) + ((v&r).bit_count()<<4)
                            + ((v&D&r).bit_count()<<2) + (D&~v&r).bit_count()
                            for s,r in zip(sizes,rows)))

    reps = {orbit(0,0):0}
    frontier = [0]
    for _ in range(R):
        nxt = []
        for v in frontier:
            for d in ds:
                if v&d: continue
                u = v|d
                h = orbit(u,0)
                if h not in reps:
                    reps[h] = u
                    nxt.append(u)
        frontier = nxt

    def mark_reps(v,dirs,k):
        current = [0]
        for _ in range(k):
            nxt = {}
            for D in current:
                for d in dirs:
                    if not d&D:
                        e = D|d
                        nxt.setdefault(orbit(v,e),e)
            current = nxt.values()
        return current

    @lru_cache(maxsize=100000)
    def pin(v):
        active = [r for r in rows if r&v]
        if len(active) <= 1:
            return int(bool(active) and v == active[0])
        return None

    ids = {("empty",):0}
    @lru_cache(maxsize=150000)
    def moment(S):
        k = len(S)
        if not k: return 0
        if k == 1: key = ("v",orbit(S[0],0))
        elif k == 2:
            a,b = S
            D = a^b
            if D.bit_count() == 1:
                key = ("edge",orbit(a&b,D))
            else:
                assert D.bit_count() == 2
                d = D&-D
                key = ("diagonal",min(orbit(a^d,D),orbit(b^d,D)))
        else:
            for v in S:
                if all(u == v or (u^v).bit_count() == 1 for u in S):
                    key = ("star",orbit(v,sum(u^v for u in S)))
                    break
            else:
                a,b = S[:2]
                D = a^b
                centers = []
                if D.bit_count() == 2:
                    d = D&-D
                    centers = [v for v in (a^d,b^d)
                               if all((v^u).bit_count() == 1 for u in S)]
                if centers:
                    assert len(centers) == 1
                    v = centers[0]
                    key = ("leaves",orbit(v,sum(v^u for u in S)))
                else:
                    assert k == 4
                    v = min(S,key=int.bit_count)
                    key = ("square",orbit(v,max(S,key=int.bit_count)^v))
        if key not in ids: ids[key] = len(ids)
        return ids[key]

    cuts = {}
    counts = Counter()
    def context(vertices,star):
        counts["stars" if star else "squares"] += 1
        fixed = [pin(v) for v in vertices]
        free = [i for i,c in enumerate(fixed) if c is None]
        N = 1 << len(free)
        M = [moment(tuple(sorted(vertices[i] for j,i in enumerate(free)
                                 if mask>>j&1))) for mask in range(N)]
        for ones in range(N):
            labels = fixed.copy()
            for j,i in enumerate(free): labels[i] = ones>>j&1
            bad = star and all(c != labels[0] for c in labels[1:])
            coeff = Counter()
            zeros = (N-1)^ones
            t = zeros
            while True:
                coeff[M[ones|t]] += (-1)**t.bit_count()
                if not t: break
                t = (t-1)&zeros
            for sign in ((-1,1) if bad else (-1,)):
                # Store homogeneous lhs <= 0, with moment 0 fixed to 1.
                cut = tuple(sorted((i,sign*a) for i,a in coeff.items() if a))
                if not cut or (len(cut)==1 and cut[0][1]<0): continue
                kind = ("forbidden" if sign==1 else
                        "star positivity" if star else "square positivity")
                cuts.setdefault(cut,(kind,vertices,ones))

    for v in reps.values():
        dirs = [d for d in ds if v&d or v.bit_count()<R]
        for D in mark_reps(v,dirs,4):
            context((v,)+tuple(v^d for d in dirs if D&d),True)
        if v.bit_count()+2 <= R:
            up = [d for d in ds if not v&d]
            for D in mark_reps(v,up,2):
                a = D&-D
                context((v,v^a,v^(D^a),v^D),False)

    rr,cc,vv,b = [],[],[],[]
    for j,cut in enumerate(cuts):
        rhs = 0
        for i,a in cut:
            if i:
                rr.append(j); cc.append(i-1); vv.append(a)
            else: rhs = -a
        b.append(rhs)
    A = coo_matrix((vv,(rr,cc)),shape=(len(b),len(ids)-1),dtype=np.int64).tocsr()
    b = np.array(b,dtype=np.int64)
    print(profile,"R",R,dict(counts),"LP",A.shape,flush=True)
    opt = dict(time_limit=45)
    res = linprog(np.zeros(A.shape[1]),A_ub=A,b_ub=b,bounds=(0,None),
                  method="highs",options=opt)
    def rational(x):
        return [Fraction(float(t)).limit_denominator(10**6) for t in x]
    def matvec(M,x):
        M = M.tocsr()
        return [sum(int(M.data[j])*x[M.indices[j]]
                    for j in range(M.indptr[i],M.indptr[i+1]))
                for i in range(M.shape[0])]
    if res.success:
        x = rational(res.x)
        ok = min(x,default=0)>=0 and all(a<=int(bi) for a,bi in zip(matvec(A,x),b))
        print("primal exact:",ok,"max denominator",max(t.denominator for t in x),
              flush=True)
    elif res.status == 2:
        dual = linprog(np.ones(len(b)),A_ub=-A.T,b_ub=np.zeros(A.shape[1]),
                       A_eq=b.reshape(1,-1),b_eq=[-1],bounds=(0,None),
                       method="highs",options=opt)
        if not dual.success:
            print("dual search:",dual.message,flush=True)
        else:
            y = rational(dual.x)
            val = sum(t*int(bi) for t,bi in zip(y,b))
            ok = min(y)>=0 and min(matvec(A.T,y),default=0)>=0 and val<0
            supp = [(t,desc) for t,desc in zip(y,cuts.values()) if t]
            print("Farkas exact:",ok,"rhs",val,"support",
                  Counter(desc[0] for t,desc in supp),flush=True)
            if ok and len(supp)<=24: print(supp,flush=True)
    else:
        print(res.message,flush=True)
    moment.cache_clear()
    orbit.cache_clear()
    pin.cache_clear()

experiment((3,7,0),4)
experiment((3,0,7),4)
experiment((0,10,0),5)
```
