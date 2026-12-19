```python
import itertools, time
from functools import lru_cache
from collections import Counter
import numpy as np

# Sweep the full 3^21 period-three parameter space, by reading rows rather
# than columns. A row is normalized to (0,x,y) in C5. Keep the whole set
# of reachable normalized rows, not just one greedy extension.
T=list(itertools.product((1,2,3),repeat=3))
P=list(itertools.product(range(5),repeat=2))
U=[(0,x,y) for x,y in P]
walk=[set(),{1,4},{0,2,3},{1,2,3,4}]
start=time.monotonic()
def allowed(h,v,k,small):
    for i in range(3):
        q=(i+1)%3
        if h[i]+v[q]==2 or k[i]+v[i]==2: return False
        if h[i]+k[i]+v[i]+v[q]==5: return False
    if small:
        if sum(h) in (3,5) or sum(k) in (3,5): return False
        # A nonfacial short winding cycle with two vertical edges takes
        # one horizontal arc in each row, the two arcs partitioning C3.
        for i in range(3):
            q=(i+1)%3
            if min(h[i]+sum(k)-k[i],k[i]+sum(h)-h[i])+v[i]+v[q]==5:
                return False
    return True
def transitions(small):
    return [[(v,k) for v in range(27) for k in range(27)
             if allowed(h,T[v],T[k],small)] for h in T]
E=transitions(False)
E3=transitions(True)
def count_domain(E):
    a=[1]*27
    for _ in range(3):
        b=[0]*27
        for h in range(27):
            for _,k in E[h]: b[k]+=a[h]
        a=b
    return sum(a)
big,small=count_domain(E),count_domain(E3)
print('period-three labeled, locally eligible (exact for n>=6), eligible n=3:',
      27**7,big,small,flush=True)

# D[i]: allowable translations of the next core column relative to the
# current one. Every listed translation must work for all four rows.
# The resulting one-block shifts are the Minkowski sum of the three D[i].
# With >=3 shifts, every total shift, hence zero, is attainable in r>=2
# blocks. With a singleton d!=0, repetition five times closes the walk.
class Autom:
    def __init__(self,D):
        self.D=D
        self.row=tuple(sum(1<<j for j,s in enumerate(U) if all(
            all((s[(i+1)%3]+z-s[i])%5 in walk[h[i]] for z in D[i])
            for i in range(3))) for h in T)
        R=[]
        for v in T:
            rr=[]
            for a in U:
                bits=0
                for l,b in enumerate(U):
                    for dy in walk[v[0]]:
                        if (all((b[i]+dy-a[i])%5 in walk[v[i]] for i in (1,2))
                            and all((b[(i+1)%3]+dy+z-a[i])%5!=0
                                    for i in range(3) for z in D[i])):
                            bits |= 1<<l
                            break
                rr.append(bits)
            R.append(rr)
        self.R=R
        # Lookup tables for the union of relation rows in each 5-bit chunk.
        self.tab=[]
        for rr in R:
            tab=[]
            for i in range(5):
                part=[0]*32
                for b in range(1,32):
                    lb=b&-b
                    part[b]=part[b^lb]|rr[5*i+lb.bit_length()-1]
                tab.append(part)
            self.tab.append(tab)
        self.image=lru_cache(None)(self._image)
    def _image(self,v,m):
        t=self.tab[v]
        return t[0][m&31]|t[1][(m>>5)&31]|t[2][(m>>10)&31]|t[3][(m>>15)&31]|t[4][m>>20]
    def count(self,E):
        a={(h,m):1 for h,m in enumerate(self.row) if m}
        sizes=[len(a)]
        for _ in range(3):
            b=Counter()
            for (h,m),cnt in a.items():
                dest=[self.image(v,m) for v in range(27)]
                for v,k in E[h]:
                    z=dest[v]&self.row[k]
                    if z: b[k,z]+=cnt
            a=b
            sizes.append(len(a))
        return sum(a.values()),sizes

auto={}
for d in (0,1,2):
    o=auto[d]=Autom(((0,),(0,),(d,)))
    print('single twist',d,'local accepted and DFA widths',o.count(E),
          'n=3 eligible accepted',o.count(E3)[0],flush=True)

def union_count(E,oo,deadline):
    # Histories with identical last-row reach masks have exactly the same
    # continuations. The empty tuple component is simply an impossible lift.
    a={(h,tuple(o.row[h] for o in oo)):1 for h in range(27)}
    for depth in range(3):
        b=Counter()
        for ix,((h,ms),cnt) in enumerate(a.items()):
            if ix%128==0 and time.monotonic()>deadline: return None
            if depth==2:
                # The suffix has just one band. Bit-parallel union on its
                # 729 options avoids building an unnecessary final DFA.
                good=0
                for idx,(o,m) in enumerate(zip(oo,ms)):
                    if m: good |= accepted_last(o,h,m,E)
                b[0]+=cnt*good.bit_count()
            else:
                images=[[o.image(v,m) for v in range(27)] for o,m in zip(oo,ms)]
                for v,k in E[h]:
                    ns=tuple(im[v]&o.row[k] for im,o in zip(images,oo))
                    if any(ns): b[k,ns]+=cnt
        a=b
    return sum(a.values())
caches={}
def accepted_last(o,h,m,E):
    cache=caches.setdefault((id(o),id(E)),{})
    key=(h,m)
    if key not in cache:
        adj=[o.image(v,m) for v in range(27)]
        bits=0
        for j,(v,k) in enumerate(E[h]):
            if adj[v]&o.row[k]: bits |= 1<<j
        cache[key]=bits
    return cache[key]

deadline=start+248
print('single-twist union, valid for every r divisible by 5:',
      union_count(E,list(auto.values()),deadline),flush=True)
# Two flexible interfaces: try all positions and baseline twists. We count
# each separately; these certificate classes can overlap.
flex={}
for fixed in range(3):
    for d in range(5):
        if time.monotonic()>deadline-10: break
        D=[(0,2)]*3
        D[fixed]=(d,)
        o=Autom(tuple(D))
        flex[fixed,d]=o
        print('two flexible cuts; fixed phase,d,covered for every r>=2:',
              fixed,d,o.count(E)[0],flush=True)
if len(flex)==15 and time.monotonic()<deadline-8:
    # Compact exact count for a few complementary certificates at a time.
    for fs in [[(0,0)],[(0,1),(1,1)],[(0,2),(1,2),(2,2)]]:
        if time.monotonic()>deadline-5: break
        print('untwisted or flexible',fs,union_count(E,[auto[0]]+[flex[key] for key in fs],deadline),
              flush=True)
print('seconds',round(time.monotonic()-start,1))
```
