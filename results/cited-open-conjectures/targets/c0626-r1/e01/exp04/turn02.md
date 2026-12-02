```python
from itertools import product
from functools import lru_cache
from collections import Counter
import ctypes.util, importlib.util

print("Presburger backends:",
      [(p, bool(importlib.util.find_spec(p))) for p in ("islpy","z3","pysmt")],
      [(p, ctypes.util.find_library(p)) for p in ("isl","z3")], flush=True)

def search(q):
    types = list(product(range(3), repeat=4))
    L, W = (3*q-1,3*q), 3*q
    use = {t:(t[0]+t[2],t[1]+t[3]) for t in types}

    @lru_cache(None)
    def shifts(t,rev):
        a,b,c,d=t
        U,V=use[t]
        cells=[set() for _ in range(4)]
        for i,j,k,l in product(range(a+1),range(b+1),range(c+1),range(d+1)):
            end=(k+l)%2
            start=(i+j+end)%2
            x,y=i+k,j+l
            if rev: x,y=U-x,V-y
            cells[2*start+end].add(x+W*y)
        return tuple(tuple(sorted(s)) for s in cells)

    def advance(row,steps):
        out=[0,0]
        for s in (0,1):
            if row[s]:
                for t in (0,1):
                    for z in steps[2*s+t]:
                        out[t] |= row[s]<<z
        return out

    @lru_cache(None)
    def arc(t,h,rev):
        if not h: return (1,0,0,1)
        old=arc(t,h-1,rev)
        st=shifts(t,rev)
        return tuple(advance(old[:2],st)+advance(old[2:],st))

    def dilate(z,f,s):
        step=1
        while f:
            k=min(step,f)
            z |= z<<(k*s)
            f-=k
            step*=2
        return z

    def hits(z,w,shift):
        if shift>=0: return bool(z & (w<<shift))
        return bool((z<<(-shift)) & w)

    profile=Counter()
    no00=Counter()
    example=[]
    for h in range(1,q+1):
        m=2*q-h
        for u in types:
            ux,uy=use[u]
            if h*ux>L[0] or h*uy>L[1]: continue
            U=arc(u,h,False)
            filled={}
            for v in types:
                if h==q and u>v: continue
                vx,vy=use[v]
                f,g=L[0]-h*ux-m*vx,L[1]-h*uy-m*vy
                if min(f,g)<0: continue
                if (f,g) not in filled:
                    filled[f,g]=tuple(dilate(dilate(z,f,1),g,W) for z in U)
                A=filled[f,g]
                B=arc(v,m,True)
                closed=anypath=0
                for j in (1,2,3):
                    shift=(3-j)*q+W*j*q-m*(vx+W*vy)
                    at00=hits(A[0],B[0],shift)
                    anyhit=at00 or any(hits(A[i],B[k],shift)
                                       for i,k in ((1,2),(2,1),(3,3)))
                    closed |= int(at00)<<(j-1)
                    anypath |= int(anyhit)<<(j-1)
                profile[anypath]+=1
                if not closed: no00[anypath]+=1
                if not anypath and len(example)<3: example.append((h,u,v,f,g))
    print("q",q,"tested",sum(profile.values()),"split masks",sorted(profile.items()),
          "no simultaneous zero boundary",sorted(no00.items()),"zero examples",example,flush=True)
    arc.cache_clear()
    shifts.cache_clear()

for q in (4,8,16,32,64):
    search(q)
```
