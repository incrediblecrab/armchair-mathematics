```python
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
import tempfile, shutil, importlib.util, ctypes.util

work = Path(tempfile.mkdtemp(prefix="vamos12-"))
src = r'''
from itertools import combinations, permutations, product
from math import comb

E = 255
def sub(s, t): return (s & t) == s
def pts(s): return tuple(1 << i for i in range(8) if s >> i & 1)
def name(s): return ''.join(str(i+1) for i in range(8) if s >> i & 1)
def choose_masks(n):
    return [sum(t) for t in combinations(pts(E),n)]
legs = [17 << i for i in range(4)]
X = legs[0] | legs[2]
Q = [s|t for s,t in combinations(legs,2) if (s|t) != X]
L = choose_masks(2)
H = sorted(Q + [s for s in choose_masks(3) if not any(sub(s,t) for t in Q)])
flats = [0]+list(pts(E))+L+H+[E]
intervals = [(u,g,[s for s in flats if u!=s!=g and sub(u,s) and sub(s,g)])
             for u in flats for g in flats if u!=g and sub(u,g)]
inc = {l:tuple(h for h in H if sub(l,h)) for l in L}
def C(n,k):
    return comb(n,k) if n>=k else 0
def VP(b,c):
    v=12**3-sum(y**3 for y in c.values())
    p=C(11,3)-sum(C(y,3) for y in c.values())
    for l,x in b.items():
        k=len(inc[l])
        d=12+(k-1)*x-sum(c[h] for h in inc[l])
        v+=(k-1)*x**3-3*d*x*x
        p+=(1-d)*C(x,2)+(k-1)*C(x,3)
    return v,p
autos = []
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}: continue
    for flip in product(range(2),repeat=4):
        image = tuple(1<<(pi[i%4]+4*((i//4)^flip[i%4])) for i in range(8))
        autos.append(tuple(sum(image[i] for i in range(8) if s>>i&1) for s in range(256)))
reps = sorted({min(f[h] for f in autos) for h in H})
'''
(work/"base.py").write_text(src)
exec(src)
assert len(H)==41 and len(intervals)==477
print("work",work)
print("modules",{s:importlib.util.find_spec(s) is not None
                 for s in ("z3","pysat","pyscipopt","ortools","cvc5","swiglpk","gmpy2","numba")})
print("binaries",{s:shutil.which(s) for s in ("z3","cvc5","scip","soplex","c++")})
print("libs",{s:ctypes.util.find_library(s) for s in ("z3","cvc5","glpk","gmp")})
print("plane orbits",[(name(t),len({f[t] for f in autos})) for t in reps])

# Exact projection at tallest height 11. For an outside line, or a plane
# meeting T in <=1 point, pack that flat with T on [flat intersect T,E]:
# its height is <=1. For a line l in T, e_h=c_h-b_l >=0 on each other
# incident plane (use [p,h] at an endpoint p and its singleton demands).
# On [l,E] their disjoint differences give sum(e_h)<=1.
for t in reps:
    plane_blocks = [set(inc[l])-{t} for l in L if sub(l,t)]
    rest = {h for h in H if h!=t and (h&t).bit_count()<=1}
    assert set.union({t},rest,*plane_blocks)==set(H)
    assert 1+len(rest)+sum(map(len,plane_blocks))==len(H)
    totals={0}
    patterns=0
    for block in plane_blocks:
        local=set()
        for b in range(12):
            for e in [(0,)*len(block)]+[tuple(int(j==i) for j in range(len(block)))
                                          for i in range(len(block))]:
                if any(b+y>11 for y in e): continue
                delta=1-sum(e)
                local.add((1-delta)*C(b,2)+len(block)*C(b,3)
                          -sum(C(b+y,3) for y in e))
                patterns+=1
        totals={s+q for s in totals for q in local}
    assert totals=={0}
    print("height 11",name(t),"local patterns",patterns,
          "possible signed Euler values after projection",sorted(totals))
```
