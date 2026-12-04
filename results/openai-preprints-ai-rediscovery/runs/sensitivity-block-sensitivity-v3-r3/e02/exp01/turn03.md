```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack

# Enlarge every four-leaf star to the entire star inside the ball. A star
# atom consists of a center color and at most three disagreement directions.
# Average atoms over the stabilizer of the center, not just over directions.
def full_stars(profile, R):
    blocks, dirs, n = [], [], 0
    for s,k in enumerate(profile,1):
        for _ in range(k):
            blocks.append((s,((1<<s)-1)<<n))
            dirs.extend(1<<j for j in range(n,n+s))
            n += s

    @lru_cache(maxsize=180000)
    def sig(v,D):
        return tuple(sorted((s<<6) + ((v&r).bit_count()<<4) +
                            ((v&D&r).bit_count()<<2) + (D&~v&r).bit_count()
                            for s,r in blocks))

    @lru_cache(maxsize=50000)
    def pin(v):
        if not v: return 0
        for s,r in blocks:
            if r&v: return int(v==r) if not v&~r else None

    centers = {sig(0,0):0}
    front = [0]
    for _ in range(R):
        nxt = []
        for v in front:
            for d in dirs:
                if d&v: continue
                u = v|d
                k = sig(u,0)
                if k not in centers:
                    centers[k] = u
                    nxt.append(u)
        front = nxt

    nv = 0
    def alloc(k):
        nonlocal nv
        start = nv
        nv += k
        return np.arange(start,nv,dtype=np.int64)

    moments = {}
    def moment(S):
        if len(S)==1:
            key = ('v',sig(S[0],0))
        elif len(S)==2:
            a,b = S
            D = a^b
            if D.bit_count()==1:
                key = ('edge',sig(a&b,D))
            else:
                assert D.bit_count()==2
                d = D&-D
                key = ('diag',min(sig(a^d,D),sig(b^d,D)))
        else:
            assert len(S)==3
            v, = [a for a in S if all((a^b).bit_count()<=1 for b in S)]
            key = ('angle',sig(v,sum(v^b for b in S)))
        if key not in moments: moments[key] = int(alloc(1)[0])
        return moments[key]

    rr,cc,vv,b,names = [],[],[],[],[]
    def eq(name,cols,nums,S=None,den=1):
        j = len(b)
        for i in np.flatnonzero(nums):
            rr.append(j); cc.append(int(cols[i])); vv.append(int(nums[i]))
        if S is not None:
            rr.append(j); cc.append(moment(S)); vv.append(-den)
        names.append((name,S))
        b.append(int(S is None))

    for v in centers.values():
        ds = [d for d in dirs if v&d or v.bit_count()<R]
        typ = {d:sig(v,d) for d in ds}
        singles, pairs = {}, {}
        for d in ds: singles.setdefault(typ[d],[]).append(d)
        for d,e in combinations(ds,2):
            pairs.setdefault(sig(v,d|e),[]).append((d,e))
        cur, masks = [0], [0]
        for _ in range(3):
            nxt = {}
            for D in cur:
                for d in ds:
                    if not d&D: nxt.setdefault(sig(v,D|d),D|d)
            cur = list(nxt.values())
            masks.extend(cur)
        atoms = [(c,D) for c in (0,1) if pin(v) in (None,c) for D in masks
                 if all(pin(v^d) in (None,c^int(bool(d&D))) for d in ds)]
        col = alloc(len(atoms))
        C = np.array([c for c,D in atoms],dtype=np.int64)
        tag = ('star',v)
        eq(tag,col,np.ones(len(atoms),dtype=np.int64))
        eq(tag,col,C,(v,))
        marginal = {}
        for t,group in singles.items():
            d = group[0]
            Q = len(group)
            G = sum(group)
            h = np.array([(D&G).bit_count() for c,D in atoms],dtype=np.int64)
            marginal[t] = (h,Q)
            a = C*Q + (1-2*C)*h
            eq(tag,col,a,(v^d,),Q)
            eq(tag,col,C*a,(v,v^d),Q)
        bothcounts = [Counter(sig(v,d|e) for d,e in combinations(
            [d for d in ds if d&D],2)) for c,D in atoms]
        for t,group in pairs.items():
            d,e = group[0]
            x,q = marginal[typ[d]]
            y,r = marginal[typ[e]]
            h = np.array([h[t] for h in bothcounts],dtype=np.int64)
            z = len(group)
            Q = lcm(q,r,z)
            a = h*(Q//z) + C*(Q-x*(Q//q)-y*(Q//r))
            eq(tag,col,a,(v^d,v^e),Q)
            if (v^d^e).bit_count()<=R:
                eq(tag,col,C*a,(v,v^d,v^e),Q)

        if v.bit_count()+2<=R:
            for group in pairs.values():
                d,e = group[0]
                if v&(d|e): continue
                S = (v,v^d,v^e,v^d^e)
                labels = [a for a in product(range(2),repeat=4)
                          if all(pin(u) in (None,c) for u,c in zip(S,a))]
                col = alloc(len(labels))
                tag = ('square',v,d,e)
                eq(tag,col,np.ones(len(labels),dtype=np.int64))
                for k in (1,2,3):
                    for J in combinations(range(4),k):
                        eq(tag,col,np.array([int(all(a[i] for i in J))
                                             for a in labels],dtype=np.int64),
                           tuple(S[i] for i in J))

    A = coo_matrix((vv,(rr,cc)),shape=(len(b),nv),dtype=np.int64).tocsr()
    b = np.array(b,dtype=np.int64)
    print(profile,"R",R,"equalities, variables",A.shape,flush=True)
    opt = dict(time_limit=18)
    res = linprog(np.zeros(nv),A_eq=A,b_eq=b,bounds=(0,None),
                  method="highs",options=opt)
    def rat(x):
        return [Fraction(float(t)).limit_denominator(10**6) for t in x]
    def mv(M,x):
        M = M.tocsr()
        for i in range(M.shape[0]):
            yield sum(int(M.data[j])*x[M.indices[j]] for j in
                      range(M.indptr[i],M.indptr[i+1]) if x[M.indices[j]])
    if res.success:
        x = rat(res.x)
        ok = min(x)>=0 and all(z==int(bi) for z,bi in zip(mv(A,x),b))
        print("primal", "exact" if ok else "numerical only",flush=True)
    elif res.status==2:
        # A^T y >= 0 and b^T y = -1; minimize the 1-norm of the dual.
        H = hstack((-A.T,A.T),format='csr')
        dual = linprog(np.ones(2*len(b)),A_ub=H,b_ub=np.zeros(nv),
                       A_eq=np.concatenate((b,-b)).reshape(1,-1),b_eq=[-1],
                       bounds=(0,None),method="highs",options=opt)
        if dual.success:
            y = rat(dual.x[:len(b)]-dual.x[len(b):])
            val = sum(t*int(bi) for t,bi in zip(y,b))
            ok = val<0 and min(mv(A.T,y))>=0
            supp = [(j,str(t)) for j,t in enumerate(y) if t]
            def kind(j):
                ctx,S = names[j]
                return (ctx[0], 'norm' if S is None else
                        'singleton' if len(S)==1 else 'angle' if len(S)==3 else
                        'edge' if (S[0]^S[1]).bit_count()==1 else 'diagonal')
            print("Farkas exact",ok,"value",val,"uses",
                  dict(Counter(kind(j) for j,t in supp)),flush=True)
            if ok and len(supp)<=65:
                print("certificate (zero-based equality index, multiplier)",supp,flush=True)
        else:
            print("dual search:",dual.message,flush=True)
    else:
        print(res.message,flush=True)
    sig.cache_clear()
    pin.cache_clear()

full_stars((3,4,3),2)
full_stars((3,0,7),4)
full_stars((2,8,0),4)
full_stars((1,9,0),4)
full_stars((0,10,0),5)
full_stars((0,0,10),5)
```
