```python
from pathlib import Path
from importlib.util import find_spec
from ctypes.util import find_library
from shutil import which
from tempfile import mkdtemp
import os

work = Path(mkdtemp(prefix="ktt_six_", dir=".")).resolve()
print("work:", work)
print("tools:", {x: which(x) for x in ("g++", "Normaliz", "isl_polyhedron_sample", "z3")})
print("libraries:", {x: find_library(x) for x in ("isl", "z3", "gmp", "lrcalc")})
print("modules:", {x: bool(find_spec(x)) for x in ("islpy", "z3", "lrcalc", "pysat")})

src = r'''
from itertools import combinations_with_replacement, permutations
from collections import defaultdict, Counter
from functools import lru_cache

def comp(t,r):
    return tuple(t-x for x in r[::-1])

def lr(p,q,r,limit=None):
    """Count lattice reading words of SSYT of shape r/p and content q."""
    if sum(p)+sum(q)!=sum(r) or any(x>y for x,y in zip(p,r)):
        return 0
    q=tuple(x for x in q if x)
    if not q: return int(p==r)
    n=len(p); k=len(q)
    @lru_cache(None)
    def rows(i,used,prev):
        if i==n: return int(used==q)
        width=r[i]-p[i]
        # At most i+1 letters can occur in the i-th zero-indexed row.
        L=min(k,i+1)
        caps=[min(width,q[j]-used[j],used[j-1]-used[j] if j else width)
              for j in range(L)]
        tail=[0]*(L+1)
        for j in reversed(range(L)): tail[j]=tail[j+1]+caps[j]
        if tail[0]<width: return 0
        row=[0]*k
        def put(j,left,upper):
            if j==L:
                return rows(i+1,tuple(a+b for a,b in zip(used,row)),tuple(row)) if not left else 0
            # Lower-row cells <= j+1 must lie under an inner cell or
            # under an upper-row entry <= j.
            hi=min(caps[j],left,upper-(width-left))
            total=0
            for z in range(max(0,left-tail[j+1]),hi+1):
                row[j]=z
                total+=put(j+1,left-z,upper+prev[j])
                if limit is not None and total>=limit: return limit
            return total
        return put(0,width,p[i-1]-p[i] if i else width)
    ans=rows(0,(0,)*k,(0,)*k)
    rows.cache_clear()
    return ans

def atomlist(max_t=7):
    # Store symmetric triples of factors in a 6 x t rectangle.
    # The log's six-part atoms all have Euler form one. For arm p its
    # jumps are the successive differences of (t,p1,...,p6,0);
    # self-Euler one means the three squared jump norms sum to t*t+2.
    smaller=[]
    for t in range(1,max_t+1):
        ps=[a[::-1] for a in combinations_with_replacement(range(t+1),6)]
        ps.sort()
        def norm(p):
            x=(t,)+p+(0,)
            return sum((a-b)**2 for a,b in zip(x,x[1:]))
        indexed=defaultdict(list)
        for p in ps: indexed[sum(p),norm(p)].append(p)
        metadata=[(p,sum(p),norm(p)) for p in ps]
        fresh=set()
        for i,(p,sp,hp) in enumerate(metadata):
            for j in range(i,len(ps)):
                q,sq,hq=metadata[j]
                for r in indexed.get((6*t-sp-sq,t*t+2-hp-hq),()):
                    if r<q: continue
                    if not lr(p,q,comp(t,r),1): continue
                    for u,a,b,c in smaller:
                        def minus(x,y):
                            z=tuple(v-w for v,w in zip(x,y))
                            return z if t-u>=z[0] and z[-1]>=0 and all(v>=w for v,w in zip(z,z[1:])) else None
                        v=minus(p,a)
                        if v is None: continue
                        w=minus(q,b)
                        if w is None: continue
                        z=minus(r,c)
                        if z is not None and lr(v,w,comp(t-u,z),1): break
                    else:
                        fresh.update((t,*s) for s in permutations((p,q,r)))
        smaller.extend(sorted(fresh))
        ordinary=sorted((p,q,comp(u,r)) for u,p,q,r in smaller if r[-1]==0)
        print("width",t,"new symmetric orbits",len({tuple(sorted(x[1:])) for x in fresh}),
              "ordinary cumulative",len(ordinary),flush=True)
        if len(ordinary)>=114: break
    return ordinary

if __name__=="__main__":
    import json
    from pathlib import Path
    A=atomlist()
    assert len(set(A))==114 and all(lr(*s,2)==1 for s in A)
    Path(__file__).with_name("atoms.json").write_text(json.dumps(A))
    print("ordinary atom width histogram:",sorted(Counter(s[2][0] for s in A).items()))
'''
f=work/"six.py"
f.write_text(src)
exec(compile(src,str(f),"exec"),{"__name__":"__main__","__file__":str(f)})
```
