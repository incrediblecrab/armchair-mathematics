```python
from collections import Counter
from functools import lru_cache

H = (1, 1, 2, 2, 14, 16, 16, 112)
E = [(r, c) for r, h in enumerate(H) for c in range(7) if h >> c & 1]
C = tuple(sum(1 << r for r, h in enumerate(H) if h >> c & 1) for c in range(7))
assert len(E) == 12

def split(degrees, mask):
    return tuple(tuple(sorted((d for j, d in enumerate(degrees)
                               if ((mask >> j) & 1) == b), reverse=True)) for b in (1, 0))

@lru_cache(None)
def feasible(a, b, c, d):
    # Rows of margins a may not meet columns of margins c.
    # Check every source-row cut, taking the worst rows of each kind.
    assert sum(a) + sum(b) == sum(c) + sum(d)
    return all(sum(a[:s]) + sum(b[:t]) <=
               sum(min(t, z) for z in c) + sum(min(s+t, z) for z in d)
               for s in range(len(a)+1) for t in range(len(b)+1))

def lm(m, u):
    return ((1 << m) - 1) | (((1 << u) - 1) << 4)

def local(sp):
    ar = [4]*4 + [5]*3
    ac = [6 + int(j == sp) - z.bit_count() for j, z in enumerate(C)]
    br = [6 - z.bit_count() for z in H]
    bc = [4]*4 + [5]*4
    A = {J: [(m,u) for m in range(5) for u in range(4)
             if feasible(*split(ar,lm(m,u)), *split(ac,J))] for J in range(1,128)}
    B = {I: [(m,u) for m in range(5) for u in range(5)
             if feasible(*split(br,I), *split(bc,lm(m,u)))] for I in range(1,256)}
    D = {e:set() for e in E}
    for I, yp in B.items():
        if not yp:
            continue
        for J, xp in A.items():
            n = 12-I.bit_count()-J.bit_count()
            if n < 0 or not xp:
                continue
            e = [(r,c) for r,c in E if I >> r & 1 and J >> c & 1]
            if len(e) != 1:
                continue
            for xm,xu in xp:
                for ym,yu in yp:
                    if xm+xu+ym+yu == n and xm+ym <= 4:
                        D[e[0]].add((I,J,xm,xu,ym,yu))
    return D

def pack(sp, D):
    D = {e:set(S) for e,S in D.items()}
    for e,S in D.items():
        if not S:
            return ("empty local domain",e), D
    while True:
        changed = False
        for side, N in ((0,8),(1,7)):
            for v in range(N):
                edges = [e for e in E if e[side] == v]
                if not edges:
                    continue
                cap = (2 if side == 0 else 1-int(v == sp)) + len(edges)
                umax = 4 if side == 0 else 3
                def project(s):
                    return (s[1],s[4],s[5]) if side == 0 else (s[0],s[2],s[3])
                pools = [{project(s) for s in D[e]} for e in edges]
                def compatible(h,m,u,j,p,q):
                    return not (h & j) and m+p <= 4 and u+q <= umax and m+p+u+q <= cap
                for ix,e in enumerate(edges):
                    rest = {(0,0,0)}
                    for k,L in enumerate(pools):
                        if k != ix:
                            rest = {(h|j,m+p,u+q) for h,m,u in rest for j,p,q in L
                                    if compatible(h,m,u,j,p,q)}
                    keep = {(j,p,q) for j,p,q in pools[ix]
                            if any(compatible(h,m,u,j,p,q) for h,m,u in rest)}
                    if not keep:
                        return ("incompatible star",side,v,edges,
                                [len(P) for P in pools],cap), D
                    new = {s for s in D[e] if project(s) in keep}
                    if new != D[e]:
                        changed = True
                        D[e] = new
        if not changed:
            return ("survives",), D

print("rows",H,"columns",C,"edges",E)
summary = Counter()
for sp in range(7):
    D = local(sp)
    reason, out = pack(sp,D)
    print("degree-7 column",sp,"local counts",[len(D[e]) for e in E],
          "result",reason,flush=True)
    summary[reason[0]] += 1
    if reason[0] == "survives":
        print("remaining counts",[len(out[e]) for e in E])
print("placements",dict(summary),"distinct margin-cut decisions",feasible.cache_info().currsize)
```
