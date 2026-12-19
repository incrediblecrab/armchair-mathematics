```python
from pathlib import Path
import tempfile, ctypes.util, importlib.util, shutil

work = Path(tempfile.mkdtemp(prefix="lookup_c2_", dir=".")).resolve()
src = r'''
from itertools import combinations
from functools import lru_cache

E = (1, 2)
H = tuple((a,b) for a in range(1,5) for b in range(1,5)
          if b not in (a,5-a))
N = ((1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1),(1,-1),(-1,1),(0,0))
def part(x):
    return tuple((a-1)%4+1 for a in x)
def trans(x):
    return tuple((a-1)//4 for a in x)
def gen(x,s):
    A,B=x
    return ((1-A,B),(B,A),(A,5-B))[s]
def ref(x,f,k):
    A,B=x
    return ((5-A+4*k,B),(A,5-B+4*k),(B+4*k,A-4*k),
            (5-B+4*k,5-A+4*k))[f]
def up(x,f,k):
    i=int(f==1)
    return (ref(x,f,k)[i]>x[i]) == (k>=0)

# For fixed residues h, a subset sum is n dot trans(x) + c.
@lru_cache(None)
def rows(h):
    A,B=h
    window=(A,B,5-B,5-A)
    coeff=((1,0),(0,1),(0,-1),(-1,0))
    out=[]
    for i in range(1,5):
        for r in range(4):
            cs=[1+(v-r)//4-int(p>=i) for p,v in enumerate(window)]
            for j in range(1,5):
                row=[]
                for S in combinations(range(4),j):
                    n=tuple(sum(coeff[p][d] for p in S) for d in (0,1))
                    row.append((N.index(n),sum(cs[p] for p in S)))
                out.append(tuple(row))
    return out

@lru_cache(None)
def ranks(w):
    a,b=trans(w)
    dot=tuple(i*a+j*b for i,j in N)
    return tuple(max(dot[n]+c for n,c in row) for row in rows(part(w)))

@lru_cache(None)
def bounds(w,h):
    C=[None]*len(N)
    for rhs,row in zip(ranks(w),rows(h)):
        for n,c in row:
            t=rhs-c
            if C[n] is None or t<C[n]: C[n]=t
    assert None not in C
    return tuple(C)

def le(x,w):
    a,b=trans(x)
    return all(i*a+j*b<=c for (i,j),c in zip(N,bounds(w,part(x))))

# Right reflection labels give precisely the same neighbors as left labels
# by conjugation. Keep k as the actual label (not a distance cutoff).
def krange(x,w,f):
    y=ref(x,f,0)
    a,b=trans(y)
    i,j=((1,0),(0,1),(1,-1),(1,1))[f]
    lo=hi=None
    for (m,n),c in zip(N,bounds(w,part(y))):
        s,t=m*i+n*j,c-m*a-n*b
        if s>0:
            v=t//s
            hi=v if hi is None else min(hi,v)
        elif s<0:
            v=-((-t)//s)
            lo=v if lo is None else max(lo,v)
        elif t<0:
            return range(0)
    assert lo is not None and hi is not None
    return range(lo,hi+1)

def small(L):
    words={E:()}
    layer=[E]
    for _ in range(L):
        new=[]
        for x in layer:
            for s in range(3):
                y=gen(x,s)
                if y not in words:
                    words[y]=words[x]+(s,)
                    new.append(y)
        layer=new
    ideals={}
    down={}
    for x,word in words.items():
        I={E}
        for s in word:
            I |= {gen(y,s) for y in I}
        ideals[x]=I
        D=set()
        for i in range(len(word)):
            y=E
            for s in word[:i]+word[i+1:]: y=gen(y,s)
            D.add(y)
        assert len(D)==len(word)
        down[x]=D
    pairs=edges=zeros=marked=misses=0
    for w,I in ideals.items():
        assert {x for x in words if le(x,w)}==I
        star={x:set(down[x]) for x in I}
        for y in I:
            for x in down[y]: star[x].add(y)
        P=set()
        for x in I:
            Z=set()
            for f in range(4):
                for k in krange(x,w,f):
                    y=ref(x,f,k)
                    assert up(x,f,k)==(len(words[y])>len(words[x]))
                    Z.add(y)
            assert Z==star[x]
            assert len(Z)>=len(words[w])
            if len(Z)>len(words[w]): P.add(x)
        belowP=set().union(*(ideals[y] for y in P))
        for x in belowP-P:
            marked+=1
            if not any(y in P and len(words[y])>len(words[x]) for y in star[x]):
                misses+=1
                print("possible witness",x,w)
        pairs+=len(I)
        edges+=sum(map(len,star.values()))//2
        zeros+=len(I)-len(P)
    return dict(max_length=L,tops=len(words),pairs=pairs,edges=edges,
                zero_starts=zeros,zero_with_positive_above=marked,undetected=misses)
'''
(work/"c2.py").write_text(src)
import sys
sys.path.insert(0,str(work))
import c2
print("work:",work)
print("Presburger backends:", {s:ctypes.util.find_library(s) for s in ("isl","z3")})
print("Python modules:", {s:bool(importlib.util.find_spec(s)) for s in ("islpy","z3","ppl")})
print("executables:", {s:shutil.which(s) for s in ("z3","iscc","cvc5")})
print(c2.small(12))
```
