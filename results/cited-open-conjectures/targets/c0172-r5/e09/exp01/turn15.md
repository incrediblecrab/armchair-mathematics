```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import time, numpy as np
from pysat.solvers import Solver
start=time.monotonic()
@lru_cache(None)
def traces(k):
    if k==1: return ((0,),)
    return tuple(t+(c,) for t in traces(k-1) for c in range(min(3,max(t)+1)+1) if c!=t[-1])
@lru_cache(None)
def disks(b,i):
    if b==2: return ((),) if not i else ()
    out=[]
    for j in range(1,b-1):
        for h in range(i+1):
            for A in disks(j+1,h):
                a=tuple(tuple(v if v<=j else b+v-j-1 for v in f) for f in A)
                for B in disks(b-j,i-h):
                    z=tuple(tuple(v+j if v<b-j else b+h+v-(b-j) for v in f) for f in B)
                    out.append(((0,j,b-1),)+a+z)
    if i: out.extend(((0,b-1,b),)+D for D in disks(b+1,i-1) if not any(0 in f and b-1 in f for f in D))
    return tuple(out)
def bits(x):
    while x:
        b=x&-x; x-=b
        yield b.bit_length()-1
@lru_cache(None)
def caps(k):
    T=traces(k); n=len(T); out={}
    for i in range(1+(3 if k<=6 else 2)):
        h=4**i
        C=[np.repeat(row,h) for row in np.array(T).T]+[np.tile(np.arange(h)//4**j%4,n) for j in range(i)]
        @lru_cache(None)
        def tri(f):
            a,b,c=f
            ok=(C[a]!=C[b])&(C[b]!=C[c])&(C[a]!=C[c])
            return int.from_bytes(np.packbits(ok,bitorder="little").tobytes(),"little")
        for D in disks(k,i):
            w=(1<<(n*h))-1
            for f in D: w&=tri(tuple(sorted(f)))
            if i==0: c=w
            elif i==1: c=sum(1<<j for j in range(n) if (w>>(4*j))&15)
            else:
                z=np.frombuffer(w.to_bytes(n*h//8,"little"),np.uint8).reshape(n,h//8)
                c=int.from_bytes(np.packbits(z.any(axis=1),bitorder="little").tobytes(),"little")
            assert c
            out.setdefault(c,D)
    mins=[]
    for c in sorted(out,key=lambda x:(x.bit_count(),x)):
        if not any(s&c==s for s in mins): mins.append(c)
    return mins
bases=[tuple(tuple(map(int,f)) for f in w.split()) for w in
       ("065 076 017 167 126 236 346 486 458 568","065 076 017 167 126 286 258 235 345 568")]
long=[(0,2,0),(0,2,1),(0,2,3),(0,3,1),(0,3,2),(1,0,2),(1,3,1),(1,3,2),
      (2,1,3),(2,3,1),(2,3,2),(3,1,0),(3,1,2),(3,2,0),(3,2,1),(3,2,2),(3,2,3)]
def ring(w):
    n=len(w); F=[]; rim=[]
    for j,u in enumerate(w):
        a,b=(j,(j+1)%n) if u%2==0 else ((j+1)%n,j)
        h=1+2*n+4*j
        p={0:0,1:1+2*a,2:2+2*a,5:1+2*b,4:2+2*b,3:h,6:h+1,7:h+2,8:h+3}
        F.extend(tuple(p[z] for z in f) for f in bases[u//2])
        rim.extend((2+2*j,h))
    return F,rim
def canonical(w,sh,k):
    n=len(w); end=(sh+k-1)%(2*n); first=(end+1)//2
    rw=tuple(w[(first-1-i)%n]^1 for i in range(n))
    return min((w,sh),(rw,end%2))
def aux(w,sh,k):
    F,rim=ring(w); P=tuple((rim+rim)[sh:sh+k]); T=traces(k)
    n=1+max(max(f) for f in F); N=[set() for _ in range(n)]
    for f in F:
        for a,b in combinations(f,2): N[a].add(b); N[b].add(a)
    var=lambda v,c: 1+4*v+c
    cnf=[]
    for v,U in enumerate(N):
        cnf.append([var(v,c) for c in range(4)])
        cnf.extend([[-var(v,c),-var(v,d)] for c,d in combinations(range(4),2)])
        for u in U:
            if u<v: cnf.extend([[-var(v,c),-var(u,c)] for c in range(4)])
        if v not in P:
            for ban in combinations(range(4),min(3,len(U))-1):
                cnf.append([var(u,c) for u in U for c in range(4) if c not in ban])
    good=bad=0; calls=0
    with Solver(name='g4',bootstrap_with=cnf) as s:
        for cap in caps(k):
            if bad&cap: continue
            for j in bits(cap&~good):
                calls+=1
                if s.solve(assumptions=[var(v,c) for v,c in zip(P,T[j])]): good|=1<<j
                else:
                    bad|=1<<j; break
            if good&cap==cap: return True,calls,cap.bit_count()
    return False,calls,0

# The local arc contains exactly the sectors traversed by the rim path.
# If an end of P is on a spoke, its x vertex is a shared port, not a
# private vertex removed by the outside-arc replacement.
miss=[]; tot=Counter()
for k in range(4,9):
    cases=set(); represented=0
    for sh in (0,1):
        L=(k+sh)//2
        Q=[(w,"long") for w in long]
        if L+2>=6: Q.extend((w,"two") for w in product(range(4),repeat=2))
        for local in product(range(4),repeat=L):
            for outside,tag in Q:
                w,p=canonical(local+outside,sh,k)
                cases.add((w,p,tag)); represented+=1
    counts=Counter(); trials=0; sizes=[]
    for w,p,tag in sorted(cases):
        ok,c,size=aux(w,p,k); counts[tag,ok]+=1; trials+=c; sizes.append(size)
        if not ok: miss.append((w,p,k,tag))
    tot.update(counts)
    print("k, ordered representative pairs, symmetry-reduced tests by (outside type,success), "
          "SAT trace queries, smallest/largest certificate-cap trace counts, elapsed:",
          k,represented,dict(counts),trials,(min(sizes),max(sizes)),round(time.monotonic()-start,1),flush=True)
print("totals",dict(tot),"exception count",len(miss),"first 30",miss[:30],
      "all sector ring lengths and all markings covered with earlier length 3-5 census:",not miss)
```
