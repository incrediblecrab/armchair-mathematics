```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
import time
start=time.monotonic()
sat=lambda m: 15 if m.bit_count()>=3 else m
colors=range(4)
S=[(a,b,p,q) for a,b in product(colors,repeat=2)
   for p in range(1,16) if sat(p)==p and p>>b&1
   for q in range(1,16) if sat(q)==q and q>>a&1]
idx={s:i for i,s in enumerate(S)}
down=[sum(1<<j for j,(A,B,P,Q) in enumerate(S) if (a,b)==(A,B) and P&p==P and Q&q==Q)
      for a,b,p,q in S]
def bits(x):
    while x:
        b=x&-x; x-=b
        yield b.bit_length()-1
@lru_cache(None)
def rows(x):
    r=[[[] for _ in colors] for _ in colors]
    for j in bits(x):
        a,b,p,q=S[j]
        if not any(j!=i and down[i]>>j&1 for i in bits(x) if S[i][:2]==(a,b)):
            r[a][b].append((p,q))
    return r
edge=sum(1<<idx[a,b,1<<b,1<<a] for a,b in product(colors,repeat=2))
@lru_cache(None)
def join(l,r,mark,deg2):
    out=0
    for a,z,b in product(colors,repeat=3):
        if mark and len({a,z,b})!=3: continue
        for p,q in rows(l)[a][z]:
            for s,t in rows(r)[z][b]:
                if not mark and (q|s).bit_count()<(2 if deg2 else 3): continue
                A=15 if mark else sat(p|1<<b)
                B=15 if mark else sat(t|1<<a)
                out|=down[idx[a,b,A,B]]
    return out
def minimal(D):
    out={}
    for x in sorted(D,key=lambda x:(x.bit_count(),x)):
        if not any(a&x==a for a in out): out[x]=D[x]
    return out
# Each tree is an edge-rooted marked triangulated polygon; empty edge
# separately tracked so that adding the first ear uses degree two.
D={}; rounds=trans=0
while True:
    tmp=D.copy()
    for l,L in [(edge,None),*D.items()]:
        for r,R in [(edge,None),*D.items()]:
            for m in (0,1):
                trans+=1; q=join(l,r,m,L is None and R is None)
                tmp.setdefault(q,(L,R,m))
    new=minimal(tmp)
    if new.keys()==D.keys(): break
    D=new; rounds+=1
    print("depth/minimal",rounds,len(D),flush=True)
def nface(w): return 0 if w is None else 1+nface(w[0])+nface(w[1])
print("edge-rooted off-seam subtree antichain closed; states/joins/minima",len(S),trans,len(D))
for x,w in D.items():
    print("min rep faces,marked tree, maximal supplies at 00 and 01:",
          nface(w),w,rows(x)[0][0],rows(x)[0][1])
# Second grammar: a strip from a seam endpoint down one edge of the
# triangulation. Vertices tagged L/R are never forgotten in this initial
# test; grow an arbitrary off-seam prefix above a previously computed
# relation. Each step is monotone and can later be reused on marked paths.
print("sec",round(time.monotonic()-start,3))
```
