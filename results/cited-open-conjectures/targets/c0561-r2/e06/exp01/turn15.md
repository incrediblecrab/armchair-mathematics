```python
from itertools import combinations, permutations, product
from math import comb
from collections import Counter
from functools import lru_cache
import time

# Dense unrestricted feasibility: fix the number of outsiders, not their
# symmetry. Use a minimum-degree shadow bound to locate the support of
# the rank-four outsiders. Branch only as long as a negative score is
# still possible for some completion of the partial family.
start = time.monotonic()
end = start + 265
U = 511
layers = [[x for x in range(512) if x.bit_count()==k] for k in range(10)]
five = layers[5]
probes = sum(layers[:5],[])
w = (252,224,189,144,42)
ALL = (1<<126)-1
def sub(x):
    y=x
    while True:
        yield y
        if not y: break
        y=(y-1)&x
def comp(x,y): return x&y in (x,y)
cone = [sum(1<<j for j,y in enumerate(five) if comp(x,y)) for x in range(512)]
pos = {y:1<<j for j,y in enumerate(five)}

def kk(k):
    tab=[0]; sh=set()
    for x in layers[k]:
        sh.update(x^(1<<j) for j in range(9) if x>>j&1)
        tab.append(len(sh))
    return tab
lower=[kk(k) for k in range(10)]
def profiles(kmax,nmax,cap):
    out=[]
    def walk(k,used,n,X):
        if k>kmax:
            out.append((X,used-n))
            return
        for a in range(min(nmax-n,len(layers[k])-used)+1):
            z=lower[9-k][used+a]
            if z-n-a<=126-cap:
                walk(k+1,z,n+a,X+(k,)*a)
    walk(0,0,0,())
    return out

# For r five-edges on precisely v active vertices, split at a
# minimum-degree vertex of degree d. Its link and deletion imply
# |shadow| >= KK_4(d) + max(d, KK_5(r-d)).
def support_possible(v,r,cut):
    if not r: return v==0
    if v<5 or r>comb(v,5): return False
    return any(lower[4][d]+max(d,lower[5][r-d])<=cut
               for d in range(max(1,r-comb(v-1,5)),min(5*r//v,comb(v-1,4))+1))

ev=[]
for y in probes:
    ev.append([(t,sum(1<<j for j,x in enumerate(five) if x&y==t)) for t in sub(y)])
i4=sum(map(len,layers[:4]))
def direct(B):
    bs=set(B)
    assert len(bs)==len(B) and all(x==z or not comp(x,z) for x in B for z in B)
    sh=[y for y in probes if len({x&y for x in B})==1<<y.bit_count()]
    h=[sum(y.bit_count()==k for y in sh) for k in range(5)]
    t=sum(y.bit_count()==4 and y not in bs and (U^y) not in bs for y in sh)
    return sum(a*b for a,b in zip((252,224,189,144,84),h))-252*len(B)-42*t,h,t

# Yields a conservative lower bound on the positive part of the score
# after deleting exactly b available fives, even if more outsiders must
# still be added. Ignore probes with a vulnerable nontrivial trace. For
# the unique empty trace on a four-probe and its representation refund,
# at most 84 per deleted five can be lost, together, not per trace.
def robust(X,free,b):
    if b<0: return 10**8
    acc=0
    for j,(y,events) in enumerate(zip(probes,ev)):
        hit={x&y for x in X}
        k=y.bit_count()
        if any(t not in hit and (ys&free).bit_count()<=b for t,ys in events
               if k<4 or t!=0):
            continue
        if k==4 and not ((free&pos[U^y]) or 0 in hit): continue
        acc+=w[k]
        if k==4 and (y in X or free&pos[U^y]): acc+=42
    return acc-84*b

# Canonical unordered outsider family. Color-refine the nine points,
# keeping the designated support as a color, then permute only unresolved
# cells. Identical incidence columns need be ordered only one way.
@lru_cache(maxsize=18000)
def cellorders(words):
    return tuple(set(permutations(words)))
def key(X,support):
    inc=[sum(1<<i for i,x in enumerate(X) if x>>j&1) for j in range(9)]
    parts=[[j for j in range(9) if bool(support>>j&1)==v] for v in (False,True)]
    parts=[p for p in parts if p]
    while True:
        groups=[[sum((x>>j)&1 for j in p) for p in parts] for x in X]
        new=[]
        for p in parts:
            split={}
            for j in p:
                s=tuple(sorted(tuple(groups[i]) for i in range(len(X)) if X[i]>>j&1))
                split.setdefault(s,[]).append(j)
            new.extend(split[s] for s in sorted(split))
        if len(new)==len(parts): break
        parts=new
    best=None
    for blocks in product(*(cellorders(tuple(inc[j] for j in p)) for p in parts)):
        cols=sum(blocks,())
        code=tuple(sorted(sum(((c>>i)&1)<<j for j,c in enumerate(cols)) for i in range(len(X))))
        # Include the boundaries of support colors explicitly.
        if best is None or code<best: best=code
    return best

class Deadline(Exception): pass
class Found(Exception): pass
def clock():
    if time.monotonic()>end: raise Deadline

def run(m,shape,v,stats):
    r=shape.count(4); e=len(shape); g=m-e
    support=(1<<v)-1
    target=126-g
    order=(4,)*r+tuple(k for k in shape if k!=4)
    seen=[set() for _ in range(e+1)]
    def dfs(X,blocked,supp):
        d=len(X)
        stats['prefixes']+=1
        if stats['prefixes']%256==1: clock()
        b=target-blocked.bit_count()
        if b<0: return
        if d>=r and supp!=support: return
        if d<r and (support^supp).bit_count()>5*(r-d): return
        z=key(X,support)
        if z in seen[d]: return
        seen[d].add(z)
        if b<=5 or d==e:
            if robust(X,ALL^blocked,b)>=252*m:
                stats['robust cuts']+=1
                return
        if d==e:
            stats['full outsider orbits needing deletion search']+=1
            free=ALL^blocked
            # At exact size, arbitrary deletions need not be cost-optimal.
            # Instead enumerate unions of nontrivial erased trace classes.
            # Fill the other holes back: each restored mask adds at most
            # 84 cost and increases 252|B| by 252. A violation at size m
            # would therefore give one at some size >=m in this enumeration.
            cause=set()
            for y,events in zip(probes,ev):
                hit={x&y for x in X}
                for t,ys in events:
                    if t in hit or (y.bit_count()==4 and t==0): continue
                    a=ys&free
                    if a and a.bit_count()<=b: cause.add(a)
            hist={0}; stack=[0]
            while stack:
                h=stack.pop()
                stats['deletion unions']+=1
                if stats['deletion unions']%128==1: clock()
                kept=free^h
                B=X+tuple(y for j,y in enumerate(five) if kept>>j&1)
                # With no vulnerable trace left unaccounted for, we can
                # score this exact union directly.
                val,hv,t=direct(B)
                if val<0:
                    print("CREDIT COUNTEREXAMPLE:",sorted(B),len(B),hv,t,val,flush=True)
                    raise Found
                for a in cause:
                    z=a|h
                    if z not in hist and z.bit_count()<=b:
                        hist.add(z); stack.append(z)
            return
        for x in layers[order[d]]:
            if d<r and (U^x)&~support: continue
            if (blocked|cone[x]).bit_count()>target or any(comp(x,z) for z in X): continue
            dfs(X+(x,),blocked|cone[x],supp|(U^x) if d<r else supp)
    dfs((),0,0)

try:
    for m in (114,113,112,111,110,109,108):
        # Complement so the lower half has <=63 members. Both halves
        # are occupied in a violation with an exceptional four-set.
        shapes={}
        for p,c in profiles(4,63,m):
            if not p: continue
            for q,d in profiles(3,84,m):
                if c+d>126-m: continue
                X=p+tuple(9-k for k in q)
                vs=[v for v in range(10) if support_possible(v,p.count(4),126-m+len(p)-d)]
                if vs: shapes[X]=vs
        print("size",m,"rank multisets",len(shapes),"support subcases",sum(map(len,shapes.values())),
              "largest outsider count",max(map(len,shapes)),flush=True)
        stats=Counter()
        for X,vs in sorted(shapes.items(),key=lambda z:(len(z[0]),z[0])):
            for v in vs:
                clock()
                run(m,X,v,stats)
            print("  closed counts by rank",dict(Counter(X)),"supports",vs,flush=True)
        print("CERTIFIED no violation at size",m,dict(stats),
              "elapsed",round(time.monotonic()-start,1),flush=True)
except Deadline:
    print("UNKNOWN at size",m,"current ranks",dict(Counter(X)),"support",v,
          "partial search counts",dict(stats),flush=True)
except Found:
    pass
```
