```python
from itertools import combinations as comb, product
from functools import reduce, lru_cache
from operator import or_
from collections import Counter
import time, numpy as np
from pysat.solvers import Minisat22
start=time.monotonic()
rim=(0,1,2,3,4,10,9,8,7,6,5,11,12)
ring=(4,10,9,14)
tri=list(comb(range(14),3)); idx={f:j for j,f in enumerate(tri)}
def ix(a,b,c):return idx[tuple(sorted((a,b,c)))]
@lru_cache(None)
def triang(g):
    if len(g)<3:return ((),)
    return tuple((ix(g[0],g[k],g[-1]),)+a+b for k in range(1,len(g)-1)
                 for a in triang(g[:k+1]) for b in triang(g[k:]))
F=[];fixed=[]
for d in range(3,14):
    for S in comb(range(13),d):
        names={rim[i] for i in S}
        if not (names&{1,2} and names&{6,7}):continue
        gs=[tuple(rim[i%13] for i in range(s,t+1)) for s,t in zip(S,S[1:]+(S[0]+13,))]
        hub=tuple(ix(13,g[0],g[-1]) for g in gs)
        if d>=12:fixed.append((len(F),next((v for v in rim if v not in names),-1)))
        F.extend(hub+sum(t,()) for t in product(*(triang(g) for g in gs)))
F=np.array(F,np.uint16); n=len(F); U=(1<<n)-1
def bits(x):return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
def union(it):return reduce(or_,it,0)
present=np.zeros((len(tri),n),bool)
present[F,np.arange(n)[:,None]]=True
FB=[bits(z) for z in present];del present
EB=[[0]*14 for _ in range(14)]
for f,g in zip(tri,FB):
    for u,v in comb(f,2):EB[u][v]|=g;EB[v][u]|=g
def eligible(f,s):return not (set(f)&({1,2,6,7} if s else {1,2,6,7,11,12}))
allowA=[j for j,f in enumerate(tri) if FB[j] and eligible(f,0)]
mc=np.isin(F,allowA).sum(axis=1)
weights={m:bits(mc==m) for m in set(map(int,mc))}
def weight(g):return sum((g&b).bit_count()<<m for m,b in weights.items())
def lift(f):return tuple(v if v<10 else v+4 for v in f)
cap=tuple((18,ring[i],ring[(i+1)%4]) for i in range(4))
seams={(i,i+1) for i in (0,1,2,3,5,6,7,8)}
def adj(fs):
    N=[set() for _ in range(19)]
    for f in fs:
        for i,j in comb(f,2):N[i].add(j);N[j].add(i)
    return N
C=range(4)
def lit(v,c):return 4*v+c+1
base=[[lit(v,c) for c in C] for v in range(19)]+[[-lit(v,c),-lit(v,d)] for v in range(19) for c,d in comb(C,2)]+[[lit(4,0)]]
def three(a,b,c,d):return ((a&b)&(c|d))|((c&d)&(a|b))
def test(Fj,omitted,deadline):
    D=[tri[j] for j in F[Fj]]
    legal=U^union(EB[u][v] for f in D for u,v in comb(f,2) if v<10 and (u,v) not in seams)
    X=adj([lift(f) for f in D]+list(cap))
    inner=[lift(f) for f in D if eligible(f,1) and not set(f)&{11,12}]
    out=[lift(f) for f in D if eligible(f,1) and set(f)&{11,12}]
    pats=[tuple(f for j,f in enumerate(out) if s>>j&1) for s in range(1<<len(out))]
    todo=[legal]*len(pats); unresolved=[0]*len(pats); nw=0;bad=0
    @lru_cache(maxsize=64)
    def prepare(i):
        A=[tri[j] for j in F[i]]
        N=adj(A+[lift(f) for f in D]+list(cap))
        assert sum(map(len,N))==96 and N[18]==set(ring)
        rainbow=base+[[-lit(u,c),-lit(v,c)] for f in A if eligible(f,0)
                      for u,v in comb(f,2) for c in C]
        rainbow.extend([-lit(u,c),-lit(v,c)] for f in inner for u,v in comb(f,2) for c in C)
        dyn=[[[lit(u,c) for u in ns for c in C if c not in t]
              for t in comb(C,min(3,len(ns))-1)] for ns in N]
        return N,rainbow,dyn
    def solve(i,M):
        N,rainbow,dyn=prepare(i)
        prot=set().union(*M) if M else set()
        cl=rainbow+[[-lit(u,c),-lit(v,c)] for f in M for u,v in comb(f,2) for c in C]
        for v in range(19):
            if v not in prot:cl.extend(dyn[v])
        with Minisat22(bootstrap_with=cl) as z:
            if not z.solve():return
            model=set(z.get_model())
            col=tuple(next(c for c in C if lit(v,c) in model) for v in range(19))
        assert all(v in prot or len({col[u] for u in ns})>=min(3,len(ns)) for v,ns in enumerate(N))
        return col
    def cover(col):
        rainbow=legal^ (legal&union(FB[j] for j in allowA if len({col[k] for k in tri[j]})<3))
        nsok=[]
        for i in range(14):
            fixed={col[u] for u in X[i]}
            z=three(*[U if c in fixed else union(EB[i][j] for j in range(14) if col[j]==c)
                      for c in C])
            if i in (11,12):
                u,w=(5,12) if i==11 else (11,0)
                if col[u]!=col[w]:z|=U^union(EB[i][j] for j in range(14) if j not in (u,w))
            nsok.append(z)
        private_bad={v for v in range(14,19) if len({col[u] for u in X[v]})<min(3,len(X[v]))}
        for j,M in enumerate(pats):
            if not todo[j] or any(len({col[v] for v in f})<3 for f in M):continue
            prot=set().union(*M) if M else set()
            if private_bad-prot:continue
            cert=rainbow
            for v,z in enumerate(nsok):
                if v not in prot:cert&=z
            todo[j]&=~cert
    # Certify each exterior mark pattern, using the same coloring for every
    # subset of the inner marks on B and every allowed subset on A.
    for j in sorted(range(len(pats)),key=int.bit_count,reverse=True):
        while todo[j] and time.monotonic()<deadline:
            bit=todo[j]&-todo[j];i=bit.bit_length()-1
            col=solve(i,pats[j])
            if col is None:unresolved[j]|=bit;todo[j]^=bit;bad+=1;continue
            nw+=1;cover(col)
            assert not todo[j]&bit
    rem=[a|b for a,b in zip(todo,unresolved)]
    allpass=legal^union(rem)
    passed=(len(pats)*weight(legal)-sum(map(weight,rem)))<<len(inner)
    total=(len(pats)*weight(legal))<<len(inner)
    print("B omitted",omitted,"legal cores",legal.bit_count(),"all-mask cores",allpass.bit_count(),
          "certified/total marked instances",passed,total,"witnesses",nw,
          "failed sufficient tests",bad,"remaining core-patterns",sum(g.bit_count() for g in rem),flush=True)
    return passed,total,allpass.bit_count(),legal.bit_count()
results=[]
for j,omit in sorted(fixed,key=lambda x:(x[1]!=-1,x[1])):
    if time.monotonic()>start+274:break
    results.append(test(j,omit,start+274))
print("across processed fixed B cores [certified masks,total masks,all-mask cores,total cores]",
      list(map(sum,zip(*results))),flush=True)
```
