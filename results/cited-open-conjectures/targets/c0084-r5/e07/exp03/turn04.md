```python
from itertools import combinations
from collections import Counter, defaultdict
import numpy as np

def d_templates():
    # Coordinates 1..4 are fixed. A zero flag has at most one occupied
    # tail coordinate (its four-weight is one reflection from dominant).
    # Together with an arbitrary test reflection this needs <=3 tail slots.
    n = 7
    T = [(a,b,s) for a,b in combinations(range(n),2) for s in (1,-1)]
    def act(v,t):
        a,b,s = t
        z = list(v); z[a],z[b] = s*v[b],s*v[a]
        return tuple(z)
    def orbit1(k):
        dom = (1,)*k+(0,)*(n-k)
        pairs = [(act(dom,t),t) for t in T if act(dom,t)!=dom]
        assert len(dict(pairs))==len(pairs)
        return dom,dict(pairs)
    f0,F = orbit1(2); g0,G = orbit1(4)
    def q(v):
        f = tuple(x//2 if abs(x)==2 else 0 for x in v)
        g = tuple((x>0)-(x<0) for x in v)
        if f==f0 or g==g0: return -1
        return 2-len({e for e in (F.get(f),G.get(g)) if e is not None})
    def sig(v):
        return (tuple(sorted(v[:2])),tuple(sorted(v[2:4])),
                tuple(sorted(abs(x) for x in v[4:] if x)))
    zero = [tuple(a+b for a,b in zip(f,g)) for f,tf in F.items()
            for g,tg in G.items() if tf!=tg and
            all(a==0 or a==b for a,b in zip(f,g))]
    assert all(q(v)==0 and len(sig(v)[2])<=1 for v in zero)
    out = defaultdict(set); groups = defaultdict(list)
    for v in zero:
        h = sig(v); groups[h].append(v)
        for t in T:
            a,b,s = t
            if v[a]-s*v[b]<0:
                z = act(v,t); d = q(z)
                if d>=0: out[h].add(sig(z) if d==0 else "P")
    ids = {h:str(k) for k,h in enumerate(sorted(groups),1)}
    ids["P"] = "P"
    reach = {"P"}
    while any(h not in reach and out[h]&reach for h in groups):
        reach |= {h for h in groups if out[h]&reach}
    for h in sorted(groups):
        fixed = sum(not any(v[4:]) for v in groups[h])
        per_slot = [sum(v[k]!=0 for v in groups[h]) for k in range(4,n)]
        assert len(set(per_slot))==1
        print("signature",ids[h],h,"multiplicity fixed + per-tail-index",
              (fixed,per_slot[0]),"targets",sorted(ids[k] for k in out[h]))
    def lift(v):
        def block(k):
            return sorted(((a+1)*(1 if x>0 else -1) for a,x in enumerate(v)
                           if abs(x)==k),key=lambda a:a if a>0 else 2*n+1+a)
        p = block(2)+block(1)
        tail = [a+1 for a,x in enumerate(v) if not x]
        if sum(a<0 for a in p)%2: tail[-1] *= -1
        return tuple(p+tail)
    def left(p,t):
        a,b,s = t; a+=1; b+=1
        return tuple((1 if x>0 else -1)*(s*b if abs(x)==a else
                     s*a if abs(x)==b else abs(x)) for x in p)
    def length(p):
        return sum((p[i]>p[j]) if p[i]*p[j]>0 and p[i]>0 else
                   0 for i,j in []) if False else sum(
            int((1 if p[i]>0 else -1)<0)*2 if abs(p[i])<abs(p[j]) else 1
            for i,j in combinations(range(n),2))
    for h in sorted(reach-{"P"}):
        for v in sorted(groups[h]):
            u = lift(v)
            assert u[4:]==tuple(range(5,n+1))
            internal_pos = 0; mixed_pos = Counter(); eligible = []
            for t in T:
                a,b,s = t
                if v[a]-s*v[b]>=0: continue
                z = act(v,t); d = q(z)
                if d<0: continue
                tu = left(u,t)
                if d>0:
                    if b<4: internal_pos += 1
                    else: mixed_pos[b] += 1
                if tu==lift(z):
                    eligible.append((a+1,b+1,s,d,length(u)-length(tu)))
                    # For b>5 a mixed product has an unsorted absolute
                    # tail: entry 5 precedes an entry of magnitude <=4.
                    assert b<=4
            assert len(set(mixed_pos.values()))==1 and len(mixed_pos)==n-4
            print("u prefix",u[:4],"all positive internal + per-tail-index",
                  (internal_pos,mixed_pos[4]),"eligible (a,b,sign,q,gap)",eligible)

def e8_local():
    A = 2*np.eye(8,dtype=int)
    for i,j in [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]:
        A[i-1,j-1]=A[j-1,i-1]=-1
    I = np.eye(8,dtype=int)
    roots = list(map(tuple,I)); seen = set(roots)
    for r in roots:
        for i,d in enumerate(A@r):
            if d<0:
                z = tuple(np.array(r)-d*I[i])
                if z not in seen: roots.append(z); seen.add(z)
    assert len(roots)==120
    roots = np.array(roots)
    def act(v,r): return v-(v@r)*(A@r)
    f0,g0 = I[0],I[7]
    lam = f0+g0
    def lift(v):
        p = []
        while np.any(v<0):
            k = int(np.flatnonzero(v<0)[0]); p.append(k); v = act(v,I[k])
        assert np.array_equal(v,lam)
        rho = np.ones(8,dtype=int)
        for k in reversed(p): rho = act(rho,I[k])
        return rho,len(p)
    gamma = np.array((2,2,3,4,3,2,1,1))
    f,g = act(f0,gamma),act(g0,I[7])
    def inside(f,g): return bool(np.any(f!=f0) and np.any(g!=g0))
    def escapes(f,g):
        return [tuple(map(int,r)) for r in roots if not inside(act(f,r),act(g,r))]
    p,l = lift(f+g)
    print("E8 x: length",120-l,"escapes",escapes(f,g))
    hist = Counter(); elig = []
    for r in roots:
        f1,g1 = act(f,r),act(g,r)
        if p@r>=0 or not inside(f1,g1): continue
        ex = escapes(f1,g1)
        hist[120-len(ex)] += 1
        p1,l1 = lift(f1+g1)
        if np.array_equal(act(p,r),p1):
            elig.append((tuple(map(int,r)),120-l1,120-len(ex),ex))
    print("all upward neighbors by degree",dict(hist),
          "eligible (root,length,degree,escapes)",elig)
d_templates()
e8_local()
```
