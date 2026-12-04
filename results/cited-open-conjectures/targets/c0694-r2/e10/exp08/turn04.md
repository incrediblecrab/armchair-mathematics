```python
from itertools import permutations, combinations
from collections import Counter
import numpy as np

I=tuple(range(25)); N=tuple(range(10))
K=(0,1,3,11,12); L=(2,4,6,7,14)
F0=tuple(sorted(set(range(15))-set(K)-set(L)))
def prod(p,q): return tuple(q[x] for x in p)
def inv(p): return tuple(p.index(x) for x in range(len(p)))
def length(p):
    seen=set(); n=len(p)
    for x in range(n):
        if x not in seen:
            n-=1
            while x not in seen: seen.add(x); x=p[x]
    return n
def embed(p,U):
    v=list(I)
    for i,x in enumerate(U): v[x]=U[p[i]]
    return tuple(v)
def add(x,y,q): return (x%q+y%q)%q+q*((x//q+y//q)%q)
def mul(x,y,q,z): return (x%q*(y%q)+z*(x//q)*(y//q))%q+q*((x%q*(y//q)+(x//q)*(y%q))%q)
A=[p for p in permutations(range(5)) if length(p)%2==0]
J=[embed(a,K) for a in A]; Z=[embed(a,L) for a in A]
gi=np.array([[inv(prod(j,z)) for z in Z] for j in J],dtype=np.uint8)
P=[prod(tuple((a*(x%7)+b)%7+7*(x//7) if x<14 else x for x in I),(1,0)+I[2:])
   for a in range(1,7) for b in range(7)]
H=[tuple(add(mul(a,x,5,2),b,5) for x in I) for a in sorted({mul(i,i,5,2) for i in I[1:]}) for b in I]
hn=np.array([h for h in H if h!=I],dtype=np.uint8)
classes=np.array([0 if x in K else 1 if x in L else 2 if x>=15 else 3+x for x in I])
jk=np.array(J)[:,K]; zl=np.array(Z)[:,L]
balls=set()
for p1 in P:
    h1=hn[:,p1]
    for p2 in P:
        p=np.array(inv(p2),dtype=np.uint8)[h1]
        for q in p[np.count_nonzero(classes[p]!=classes,axis=1)<=8]:
            base=np.count_nonzero(q[list(F0)]!=F0)+np.count_nonzero(q[15:]<15)
            dk=np.count_nonzero(jk!=q[list(K)],axis=1)
            dl=np.count_nonzero(zl!=q[list(L)],axis=1)
            ii,jj=np.where(dk[:,None]+dl+base<=8)
            for w in q[gi[ii,jj]].tolist():
                v=[]
                for x in range(15,25):
                    y=w[x]
                    while y<15: y=w[y]
                    v.append(y-15)
                v=tuple(v); m=length(w)-length(v)
                if m<=4: balls.add((m,v))
def swaps(p):
    for i,j in combinations(range(len(p)),2):
        r=list(p); r[i],r[j]=r[j],r[i]; yield tuple(r)
forbid=set()
for m,b in balls:
    ball={b}
    for _ in range(4-m):
        ball |= {s for p in ball for s in swaps(p)}
    forbid.update(p for p in ball if length(p)%2==0)
assert len(forbid)==1789 and {inv(p) for p in forbid}==forbid
tm=lambda x,y:mul(x,y,3,-1)
pl=lambda x,y:add(x,y,3)
rec={x:next(y for y in range(1,9) if tm(x,y)==1) for x in range(1,9)}
frob=tuple(tm(tm(x,x),x) for x in range(9))+(9,)
M=set()
for a,b,c,d in __import__('itertools').product(range(9),repeat=4):
    if tm(a,d)==tm(b,c) or next(x for x in (a,b,c,d) if x)!=1: continue
    r=[]
    for x in N:
        n,e=(a,c) if x==9 else (pl(tm(a,x),b),pl(tm(c,x),d))
        r.append(tm(n,rec[e]) if e else 9)
    for p in (tuple(r),prod(frob,r)):
        if not length(p)%2: M.add(p)
by3={m[:3]:m for m in M}
assert len(by3)==len(M)==720
norm=np.zeros((10,10,10,10),dtype=np.uint8)
for key,m in by3.items(): norm[key]=m
cosets=[N[:3]+p for p in permutations(N[3:]) if length(N[:3]+p)%2==0]
ci={bytes(p):i for i,p in enumerate(cosets)}
def destinations(b,steps):
    w=steps[:,b]
    # The unique left M-translate fixing 0,1,2 is the coset label.
    a=np.argsort(w,axis=1)[:,:3]
    c=np.take_along_axis(w,norm[a[:,0],a[:,1],a[:,2]],axis=1)
    return np.fromiter((ci[row.tobytes()] for row in c),int,len(c))
ff=np.array(sorted(forbid),dtype=np.uint8)
two={q for t in swaps(N) for q in swaps(t)}-{N}
assert len(two)==870
tt=np.array(sorted(two),dtype=np.uint8)
from0=destinations(N,tt)
mult=Counter(map(int,from0))
print("root distance-two neighbors by multiplicity",sorted(Counter(mult.values()).items()))
rootban=set(destinations(N,ff))
candidates=[]; ban={}
for j in sorted(mult):
    if j in rootban: continue
    bj=set(destinations(cosets[j],ff))
    if j in bj: continue
    ban[j]=bj; candidates.append(j)
C=set(candidates)
print("phase-screened overlapping neighbors",len(C),"by multiplicity",
      sorted(Counter(mult[j] for j in C).items()),flush=True)
# Build a mutually phase-screened star; favor many shared centers.
stars=[]
for mode in range(8):
    pool=C.copy(); star=[0]
    while pool:
        if mode==0: j=min(pool,key=lambda k:(len(pool&ban[k]),-mult[k],k))
        elif mode==1: j=min(pool,key=lambda k:(-mult[k],len(pool&ban[k]),k))
        else:
            j=min(pool,key=lambda k:(len(pool&ban[k])//mode,
                                     ((k+1)*2654435761^(mode*2246822519))%100003,k))
        star.append(j); pool.discard(j); pool-=ban[j]
    stars.append(star)
star=max(stars,key=lambda s:(len(s),sum(mult[k] for k in s[1:])))
print("star sizes",list(map(len,stars)),"chosen",star)
hist=Counter()
for i,b in enumerate(star):
    banned=set(destinations(cosets[b],ff))
    assert banned.isdisjoint(star)
    ds=Counter(destinations(cosets[b],tt))
    for c in star[i+1:]: hist[ds[c]]+=1
print("pair counts by number of length-two relative permutations",sorted(hist.items()))
if len(star)>1:
    j=star[1]
    xs=sorted(p for p,z in zip(sorted(two),from0) if z==j)
    pin={}
    ts=list(swaps(N)); ti={p:i for i,p in enumerate(ts)}
    for x in xs:
        for i,t in enumerate(ts):
            u=prod(t,x)
            if u in ti:
                assert pin.setdefault(ti[u],i)==i
    assert len(set(pin.values()))==len(pin)
    print("first new representative",cosets[j],"length-two relatives",xs,
          "forced new-to-old V edge matches (local lex edge indices)",sorted(pin.items()))
print("No new rows claimed until their same-phase constraints are solved.")
```
