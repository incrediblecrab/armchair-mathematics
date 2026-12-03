```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import importlib.util, shutil, ctypes.util
from sympy import ZZ
from sympy.polys.rings import ring

# Type 0: put the three-red support 067 at infinity, with its blue
# owner vertical, 0 horizontal, 6 of slope 1 and 7 of slope m.
# The other five reds and p are six ordered marks on y=0.
# Each finite blue is (v_a,s*(v_a-v_i)), where i is its support
# mark, s in {1,m}, and a!=i is its join center with the anchor.
# Reflection allows p at 0,1,2. Interchanging 6,7 allows 0<m<1
# for positive m. The two substitutions below cover those cells.
A,*variables=ring("g0,g1,g2,g3,g4,z",ZZ)
g=variables[:5]; z=variables[-1]
V=[A.zero]
for u in g: V.append(V[-1]+u)
def maybezero(f):
    if not f: return True
    cs=list(f.values())
    return min(cs)<0<max(cs)
def enumerate_cell(p,positive):
    active=tuple(i for i in range(6) if i!=p)
    num,den=(z,1+z) if positive else (-z,A.one)
    heights=(den,num)
    assignments=[(s,i) for s in range(2) for i in active]
    @lru_cache(None)
    def pair(s,i,a,t,j,b):
        if a==b: return True
        ya=heights[s]*(V[a]-V[i]); yb=heights[t]*(V[b]-V[j])
        if maybezero(ya-yb): return True  # horizontal red at infinity
        if s==t and maybezero(ya-yb-heights[1-s]*(V[a]-V[b])): return True
        for d in range(6):
            if d in (a,b,i,j): continue
            if maybezero(ya*(V[b]-V[d])-yb*(V[a]-V[d])): return True
        return False
    compat={}
    for k,l in combinations(range(10),2):
        s,i=assignments[k]; t,j=assignments[l]
        for a in range(6):
            if a!=i:
                compat[k,a,l]=sum(1<<b for b in range(6)
                    if b!=j and pair(s,i,a,t,j,b))
        for b in range(6):
            if b!=j:
                compat[l,b,k]=sum(1<<a for a in range(6)
                    if a!=i and compat[k,a,l]>>b&1)
    # At most four finite blues in any non-p anchor column (the
    # vertical infinity blue makes five). Do not impose this at p.
    hist=Counter()
    def visit(rem,D,counts):
        if not rem:
            hist["full"]+=1
            if max(counts[k] for k in active)<=3: hist["at most 3"]+=1
            return
        k=min(rem,key=lambda j:(D[j].bit_count(),j))
        rest=rem-{k}; options=D[k]
        while options:
            bit=options&-options; a=bit.bit_length()-1; options-=bit
            cap=~bit if a!=p and counts[a]==3 else -1
            nxt={l:D[l]&compat[k,a,l]&cap for l in rest}
            if all(nxt.values()):
                counts[a]+=1
                visit(rest,nxt,counts)
                counts[a]-=1
    visit(set(range(10)),{k:63^(1<<i) for k,(s,i) in enumerate(assignments)},[0]*6)
    return hist
print("exact solver backends",[(k,importlib.util.find_spec(k) is not None)
      for k in ("z3","pysmt","ppl","cvc5","pysat")],
      "binaries",[(k,shutil.which(k)) for k in ("z3","cvc5")],
      "libz3",ctypes.util.find_library("z3"),flush=True)
for p in range(3):
    for pos in (False,True):
        print("p rank",p,"m cell","(0,1)" if pos else "negative",
              "anchor assignments surviving coefficient-sign test",
              dict(enumerate_cell(p,pos)),flush=True)
```
