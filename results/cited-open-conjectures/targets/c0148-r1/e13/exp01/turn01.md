```python
from functools import cache
from itertools import accumulate, groupby
from math import comb, factorial
from importlib.util import find_spec
from shutil import which

@cache
def parts(n, cap=16):
    if not n:
        return ((),)
    return tuple((i,)+p for i in range(min(n,cap),0,-1)
                 for p in parts(n-i,i))

@cache
def strips(v,r):
    groups=[(a,len(list(g))) for a,g in groupby(v)]
    def gen(j,left,p):
        if j==len(groups):
            yield p+(1,)*left
        else:
            a,c=groups[j]
            for k in range(min(c,left)+1):
                yield from gen(j+1,left-k,p+(a+1,)*k+(a,)*(c-k))
    return tuple(gen(0,r,()))

def dominated(l,u):
    return all(a<=b for a,b in zip(accumulate(l+(0,)*16),accumulate(u+(0,)*16)))

@cache
def nt(u):
    return sum(dominated(l,u) for l in parts(sum(u)))

def DB(u):
    return sum(comb(a,2) for a in u),sum(i*a for i,a in enumerate(u,1))

src=[u for u in parts(16) if u[0]>2 and len(u)>1 and u[1]>1]
assert len(src)==208
needed=set(src)
work=0
for n in range(16,0,-1):
    for u in reversed(parts(n)):  # collect same-size dependencies below u separately below
        pass
    for u in parts(n):  # descending lexicographic order
        if u not in needed: continue
        candidates=[]
        for r in range(1,len(u)+1):
            if r<len(u) and u[r-1]==u[r]: continue
            v=tuple(a-(i<r) for i,a in enumerate(u) if a-(i<r))
            other=[z for z in strips(v,r) if z!=u]
            assert u in strips(v,r) and all(dominated(z,u) for z in other)
            candidates.append((sum(map(nt,other)),r,v,other))
        cost,r,v,other=min(candidates)
        needed.update((v,*other))
        D,B=DB(u)
        work+=(cost+nt(u))*(D+1)*(B+1)

print("sizes: n, needed sources, dominated targets")
for n in range(17):
    layer=sorted(u for u in needed if sum(u)==n)
    print(n,len(layer),sum(map(nt,layer)))
print("requested sources, targets, finite source-parameters:",
      len(src),sum(map(nt,src)),sum(DB(u)[0] for u in src))
print("generic signed coefficient bound and required bits:",
      2**16*factorial(16)**2,(2**17*factorial(16)**2).bit_length())
print("dense coefficient visits before binomial-factor operations:",work)
print("available accelerators:",
      {x:find_spec(x) is not None for x in ('flint','gmpy2','numba','Cython')},
      {x:which(x) is not None for x in ('c++','g++','clang++')})
```
