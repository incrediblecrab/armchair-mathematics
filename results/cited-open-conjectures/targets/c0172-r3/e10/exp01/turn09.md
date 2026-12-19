```python
from itertools import product
from functools import lru_cache
import numpy as np

# Joint core/disk validity in two shared-supplier fans of length 2.
# Rim cycle X,U,Y,V; U adjacent only to core hub S, V only to T.
# X sees the entire S-to-T arc, Y the complementary arc (endpoints
# included). WLOG X=0,Y=1. Try U=0,V=1, and give S,T colors in {2,3}.
# Both junctions then see 0,1 and the color of S, even on an empty arc.
bits=[1<<i for i in range(4)]
cap=lambda m: 15 if m.bit_count()>=3 else m
M=[m for m in range(1,16) if cap(m)==m]
Q=[(a,b,m,n) for a,b in product(range(4),repeat=2) for m in M if m&bits[b]
     for n in M if n&bits[a]]
I={s:i for i,s in enumerate(Q)}
D=np.array([[a==c and b==d and (m&k)==k and (n&l)==l
             for c,d,k,l in Q] for a,b,m,n in Q])
def allowed(t,a): return t not in "ST" or a>=2
def passes(t,d,m):
    if d>=3: return m==15
    if m.bit_count()!=2: return False
    return (not m&1) if t=="A" else (not m&2) if t=="B" else m!=3
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
@lru_cache(None)
def unpack(k):
    return np.unpackbits(np.frombuffer(k.to_bytes(50,"little"),np.uint8),
                         bitorder="little").astype(bool)
@lru_cache(None)
def arcs(t,d):
    u,v,z=[],[],[]
    for i,(a,c,m,n) in enumerate(Q):
        for j,(cc,b,k,l) in enumerate(Q):
            if c==cc and passes(t,d,cap(n|k)):
                u.append(i); v.append(j)
                z.append(I[a,b,cap(m|bits[b]),cap(l|bits[a])])
    return tuple(np.array(x,dtype=np.intp) for x in (u,v,z))
@lru_cache(None)
def join(i,j,t,d):
    u,v,z=arcs(t,d)
    active=np.zeros(400,bool)
    active[z[unpack(i)[u]&unpack(j)[v]]]=True
    return pack(D[active].any(axis=0))
@lru_cache(None)
def terminal(x,y,a,b):
    return pack(np.array([passes(x,a,m) and passes(y,b,n) for _,_,m,n in Q]))
# Mark a polygon's vertices in the linear order S A* T B*. A dot is
# a boundary edge; joining two adjacent intervals adds the base edge.
B={}
for x,y in ["SA","ST","AA","AT","TB","BB"]:
    k=pack(np.array([allowed(x,a) and allowed(y,b) and m==bits[b] and n==bits[a]
                     for a,b,m,n in Q]))
    B[x,y,1,1]={k:(x+y,".")}
def insert(rows,k,data):
    if any((e&k)==e for e in rows): return
    for e in [e for e in rows if e&k==k]: del rows[e]
    rows[k]=data
for depth in range(25):
    old={g:set(rows) for g,rows in B.items()}
    snapshot=[(*g,k,word,tree) for g,rows in B.items() for k,(word,tree) in rows.items()]
    for x,t,a,c,i,w,s in snapshot:
        for tt,y,cc,b,j,ww,ss in snapshot:
            if t!=tt: continue
            g=(x,y,min(3,a+1),min(3,b+1))
            insert(B.setdefault(g,{}),join(i,j,t,min(3,c+cc)),(w+ww[1:],"("+s+ss+")"))
    fail=[(word,tree) for (x,y,a,b),rows in B.items()
          if x=="S" and y in "TB" and min(a,b)>=2 for k,(word,tree) in rows.items()
          if not k&terminal(x,y,a,b)]
    print("depth",depth+1,"profile minima",sum(map(len,B.values())),
          "distinct joins",join.cache_info().misses,"failures under U,V pins",len(fail),flush=True)
    if fail:
        print("first marked cores to retest:",sorted(fail,key=lambda t:len(t[0]))[:6])
        break
    if old=={g:set(rows) for g,rows in B.items()}:
        print("closed for arbitrary sizes; every marked polygon passed joint core/disk test")
        break
    if sum(map(len,B.values()))>900:
        print("size guard; only finite depths covered")
        break
```
