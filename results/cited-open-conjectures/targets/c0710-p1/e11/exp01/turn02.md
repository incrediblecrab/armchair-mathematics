```python
from pathlib import Path
import json
from itertools import combinations
from collections import Counter
work = Path("rudin_forced59_c0hgk7hu")
data = json.loads((work/"inputs.json").read_text())
src = r'''
from math import gcd, prod, isqrt
from functools import reduce, lru_cache
from sympy import factorint

def insert(b,x):
    while x:
        k=x.bit_length()-1
        if k not in b:
            b[k]=x
            return True
        x ^= b[k]
    return False

@lru_cache(None)
def fac(n):
    return dict(factorint(abs(n)))

def model(S):
    choices=[]
    for s in S:
        ds=[i-s for i in S if i!=s]
        L=prod(ds)
        r=[-L//d for d in ds]
        c=prod(p**(k//2) for p,k in fac(reduce(gcd,r)).items())
        r=tuple(v//(c*c) for v in r)
        choices.append((max(map(abs,r)),s,r,L,c))
    _,s,r,L,c=min(choices)
    y=isqrt(prod(-v for v in r))
    assert y*y==prod(-v for v in r) and y*c**5==L*L
    return s,r,L,c,y

def local(x,p):
    if p==-1: return int(x<0)
    assert x
    v=0
    while x%p==0:
        v^=1; x//=p
    if p==2:
        return v | (((x%4)//2)<<1) | (int(x%8 in (3,5))<<2)
    return v | (int(pow(x%p,(p-1)//2,p)!=1)<<1)

def dual(a,p):
    if p==-1: return a
    v=a&1
    if p==2: return (a>>2) | (a&2) | (v<<2)
    return ((a>>1)^(v*((p%4)//2))) | (v<<1)

def tors(r):
    return [tuple((a-b if j!=i else prod(a-c for c in r if a!=c))
                  for j,b in enumerate(r)) for i,a in enumerate(r)]

def descent(S, details=False):
    pivot,r,L,c,y=model(S)
    bad=sorted({2}.union(*(fac(a-b) for j,a in enumerate(r) for b in r[:j])))
    G=[-1]+bad
    n=len(G)
    globalbasis={}
    dims=[]
    for p in G:
        width=1 if p==-1 else (3 if p==2 else 2)
        target=2 if p==-1 else (6 if p==2 else 4)
        locbasis={}
        def pack(row): return sum(a<<(width*j) for j,a in enumerate(row))
        def addrow(row):
            assert reduce(int.__xor__,row,0)==0
            return insert(locbasis,pack(row))
        for row in tors(r)+[tuple(-v for v in r)]:
            addrow([local(z,p) for z in row])
        if p==-1:
            sr=sorted(r)
            for k in (0,2):
                addrow([int(b>sr[k]) for b in r])
        elif len(locbasis)<target:
            maxv=0
            for j,a in enumerate(r):
                for b in r[:j]:
                    t=a-b; k=0
                    while t%p==0: k+=1; t//=p
                    maxv=max(k,maxv)
            def test():
                for k in range(maxv+(8 if p==2 else 3)):
                    pk=p**k
                    for a in r:
                        for u in (range(1,16,2) if p==2 else range(1,p)):
                            x=a+pk*u
                            if x in r: continue
                            row=[local(x-b,p) for b in r]
                            if not reduce(int.__xor__,row,0):
                                addrow(row)
                                if len(locbasis)==target: return
            test()
        assert len(locbasis)<=target
        dims.append(len(locbasis))
        # Under split odd-degree 2-descent, local Kummer images are
        # self-orthogonal for the sum of the five quadratic Hilbert symbols.
        coeffs=[local(g,p) for g in G]
        for v in locbasis.values():
            fields=[dual((v>>(width*j))% (1<<width),p) for j in range(5)]
            row=0
            for j in range(4):
                z=fields[j]^fields[4]
                row |= sum(((z & h).bit_count()%2)<<(n*j+k)
                           for k,h in enumerate(coeffs))
            insert(globalbasis,row)
    ub=4*n-len(globalbasis)-4
    assert ub>=0
    return (ub,G,dims,len(globalbasis),model(S)) if details else ub
'''
(work/"descent.py").write_text(src)
exec(src)
freq=Counter(S for _,_,B in data["cases"] for S in combinations(B,6))
sets=sorted(freq,key=lambda S:(-freq[S],S))
for M in data["named"]:
    sets.extend(sorted(combinations(M,6),key=lambda S:(S[-1]-S[0],S))[:40])
sets=list(dict.fromkeys(sets))
res={S:descent(S,True) for S in sets}
print("rank-upper histogram (boundary)",Counter(res[S][0] for S in freq))
print("rank-upper histogram (all tests)",Counter(v[0] for v in res.values()))
for S in [s for s in sets if res[s][0]<=1][:20]:
    print(S,"boundary multiplicity",freq[S],"certificate",res[S])
print("covered boundary cases by rank<=1 alone:",sum(any(res[S][0]<=1 for S in combinations(B,6)) for _,_,B in data["cases"]))
(work/"ranked.json").write_text(json.dumps([[s,v[0]] for s,v in res.items()]))
```
