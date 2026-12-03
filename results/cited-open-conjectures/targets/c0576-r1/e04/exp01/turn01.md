```python
import tempfile, pathlib, os
work = pathlib.Path(tempfile.mkdtemp(prefix="vamos_skew_"))
src = r'''
from itertools import combinations
from functools import lru_cache
E=255
pairs=[(1<<i)|(1<<(i+4)) for i in range(4)]
A,B=pairs[0],pairs[2]
pts=[1<<i for i in range(8)]
lines=[i|j for i,j in combinations(pts,2)]
quads=set(x|y for x,y in combinations(pairs,2))-{A|B}
planes=sorted(quads|{i|j|k for i,j,k in combinations(pts,3) if not any((i|j|k)&~q==0 for q in quads)})
flats=[0]+pts+lines+planes+[E]
def sub(x,y): return x&~y==0
def base(x): return int(sub(A,x)),int(sub(B,x))
def packings(U,G):
    mid=[s for s in flats if s!=U and s!=G and sub(U,s) and sub(s,G) and (s not in pts)]
    def gen(k,used,S):
        yield tuple(S)
        for j in range(k,len(mid)):
            t=mid[j]&~U
            if not used&t:
                yield from gen(j+1,used|t,S+[mid[j]])
    return gen(0,0,[])
# Necessary implications for the set of residual height-two flats.
# Residual heights increase on proper-flat inclusions: for an unmarked
# line in a marked plane, compare the line and the mark over their meet.
var=[s for s in lines+planes if s not in (A,B)]
bit={s:1<<i for i,s in enumerate(var)}
top={s:bit.get(s,0) for s in flats}
rules=set()
for U,G in combinations(flats,2):
    if not sub(U,G): continue
    for ss in packings(U,G):
        if len(ss)<2: continue
        if any(int(sub(C,G))-int(sub(C,U)) != sum(int(sub(C,s))-int(sub(C,U)) for s in ss) for C in (A,B)): continue
        for s,t in combinations(ss,2):
            if s in bit and t in bit:
                rules.add((bit[s]|bit[t],top[U]))
for l in lines:
    if l in bit:
        for h in planes:
            if sub(l,h): rules.add((bit[l],bit[h]))
rules=sorted(rules)
ev=[s for s in var if s in lines or sub(A,s) or sub(B,s)]
def through(C,s):
    return sub(C,s) if s in planes else not any(sub(C|s,h) for h in planes)
ea=sum(bit[s] for s in ev if through(A,s))
eb=sum(bit[s] for s in ev if through(B,s))
el=sum(bit[s] for s in lines if s in bit)
evmask=sum(bit[s] for s in ev)
@lru_cache(None)
def close(x):
    while True:
        old=x
        for req,out in rules:
            if x&req==req:
                if not out: return -1
                x|=out
        if old==x: return x
def skeletons():
    # Canonical enumeration of the projection of Horn-closed sets onto ev.
    def gen(x,forbid,start):
        yield x
        for j in range(start,len(ev)):
            b=bit[ev[j]]
            if not x&b:
                z=close(x|b)
                if z>=0 and not z&forbid: yield from gen(z,forbid,j+1)
                forbid|=b
    return gen(0,0,0)
def stats(x):
    return (x&ea).bit_count(),(x&eb).bit_count(),(x&el).bit_count()
'''
(work/"core.py").write_text(src)
os.chdir(work)
exec(src)
from collections import Counter
cnt=Counter(stats(x) for x in skeletons())
print("workspace",work)
print("lines, planes, events, implications",len(lines),len(planes),len(ev),len(rules))
print("total projected skeletons",sum(cnt.values()))
print("mA,mB : [min N,max N], skeleton count")
for i,j in sorted({(i,j) for i,j,n in cnt if i<=j}):
    ns=[n for a,b,n in cnt if (a,b)==(i,j)]
    print((i,j),(min(ns),max(ns)),sum(cnt[i,j,n] for n in ns))
```
