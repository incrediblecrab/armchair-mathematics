```python
from pathlib import Path
from time import monotonic
work = Path("/tmp/one-hub-shores-n39dufej")
exec((work/"hub.py").read_text())

transfer = r'''
from itertools import permutations
TOP=15
def clip(m):
    return TOP if m.bit_count()>=3 else m
def downs(m,required):
    return [s for s in range(1,16) if s&required and s&m==s and clip(s)==s]
def pack(a,b,ma,mb):
    # The canonical endpoint palettes are 00 and 01.
    return sum(1<<(256*b+16*x+y)
               for x in downs(ma,1<<b) for y in downs(mb,1<<a))
@lru_cache(None)
def options(T,a,b):
    # Return maximal simultaneous neighbor-color guarantees in this palette.
    q=int(a!=b)
    pairs=[(x,y) for x in range(1,16) for y in range(1,16)
           if (T>>(256*q+16*x+y))&1]
    mx=[(x,y) for x,y in pairs if not any((x,y)!=(s,t) and
             (x&s,x&0|y&t)==(x,y) for s,t in pairs)]
    perm=[a]+([b] if q else [])+[c for c in range(4) if c not in (a,b)]
    def move(m): return sum(1<<perm[j] for j in range(4) if m>>j&1)
    return tuple((move(x),move(y)) for x,y in mx)
BASE=pack(0,0,1,1)|pack(0,1,2,1)
@lru_cache(None)
def polyjoin(A,B,ear,mark):
    out=0
    for b in (0,1):
        for c in range(4):
            if mark and len({0,b,c})!=3: continue
            for u,v in options(A,0,c):
                for w,z in options(B,c,b):
                    if not mark and (v|w).bit_count() < (2 if ear else 3): continue
                    out|=pack(0,b,TOP if mark else clip(u|(1<<b)),
                                   TOP if mark else clip(z|1))
    return out
def ins(front,T,witness):
    if any((u&T)==u for u in front): return False
    for u in list(front):
        if (u&T)==T: del front[u]
    front[T]=witness
    return True
def neutral_polys():
    P={}
    it=0
    while True:
        it+=1; changes=0
        items=[(BASE,(),True)]+[(s,t,False) for s,t in P.items()]
        for A,wa,ea in items:
            for B,wb,eb in items:
                for m in (0,1):
                    T=polyjoin(A,B,ea and eb,m)
                    changes+=ins(P,T,(m,wa,wb))
        print("neutral polygon round",it,"minimal nonempty tables",len(P),
              "new minima",changes,flush=True)
        if changes==0: break
    return P
'''
# Simplify the componentwise subset test.
transfer=transfer.replace("(x&s,x&0|y&t)","(x&s,y&t)")
(work/"transfer.py").write_text(transfer)
exec(transfer)
P=neutral_polys()
def size(t): return 0 if not t else 1+size(t[1])+size(t[2])
print("neutral representative face counts",
      sorted((size(t),s.bit_count()) for s,t in P.items()),flush=True)
end=monotonic()+240
for b in (12,13,14):
    if not run(b,end): break
```
