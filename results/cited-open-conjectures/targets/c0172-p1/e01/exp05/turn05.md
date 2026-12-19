```python
from collections import defaultdict, Counter, deque
from itertools import permutations, product
from functools import lru_cache
import numpy as np

# Can the rim colors themselves certify the hub? Then no hub-mask
# approximation is needed: use only seams 1,2,3 and use all three.
def faces(F): return tuple(sorted(tuple(sorted(f)) for f in F))
def incidence(F):
    d=defaultdict(list)
    for a,b,c in F:
        for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
            d[min(i,j),max(i,j)].append(k)
    return d
def fliporbit(F,I):
    maps=[]
    for p in permutations(I):
        m=list(range(1+max(map(max,F))))
        for u,v in zip(I,p): m[u]=v
        maps.append(m)
    def canon(F):
        if len(maps)==1: return faces(F)
        return min(faces(tuple(m[v] for v in f) for f in F) for m in maps)
    base=canon(F); seen={base}; q=deque([base])
    while q:
        F=q.popleft()
        yield F
        D=incidence(F)
        for (u,v),s in D.items():
            if len(s)!=2: continue
            a,b=s
            if (min(a,b),max(a,b)) in D: continue
            G=canon((set(F)-set(faces(((a,u,v),(b,u,v)))))|{(u,a,b),(v,a,b)})
            if G not in seen: seen.add(G); q.append(G)
def fan(n,center=False):
    a=[0,1,*range(3,n),2]
    if center: return faces((n,a[i-1],a[i]) for i in range(n))
    return faces((0,a[i],a[i+1]) for i in range(1,n-1))
O=faces([(0,1,5),(0,5,6),(0,6,2),(2,6,4),(2,4,1),(1,4,5),(4,5,6),(1,2,3)])
families=[('O',O,(4,5,6)),('H',fan(7),()),('H+',fan(7,True),(7,)),('8',fan(8),())]
pc=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
@lru_cache(None)
def cube(n):
    k=np.arange(4**(n-3),dtype=np.uint32)
    return np.uint8(1)<<np.array([k*0,k*0+1,k*0+2]+[(k>>(2*i))&3 for i in range(n-3)],dtype=np.uint8)

Q=(1,3,5,9,15)
def side_matrix(F):
    n=1+max(map(max,F)); b=cube(n)
    adj=[[] for _ in range(n)]
    for u,v in incidence(F): adj[u].append(v); adj[v].append(u)
    m=[np.bitwise_or.reduce(b[s],axis=0) for s in adj]
    ok=np.ones(b.shape[1],dtype=bool)
    for i in range(3,n): ok&=pc[m[i]]>=min(3,len(adj[i]))
    A=m[1][ok]; B=m[2][ok]
    return sum(int(np.any((pc[A|s]>=3)&((pc[B]>=3)|((B&t)==t))))<<(5*i+j)
               for i,s in enumerate(Q) for j,t in enumerate(Q))

def minima(xs):
    a=[]
    for x in sorted(set(xs),key=lambda x:(x.bit_count(),x)):
        if not any((y&x)==y for y in a): a.append(x)
    return a
rep={}; counts=Counter()
for name,F,I in families:
    for G in fliporbit(F,I):
        counts[name]+=1; rep.setdefault(side_matrix(G),(name,G))
keys=minima(rep); K=len(keys)
print('disks',dict(counts),'(h,L,R)=(0,1,2) distinct side matrices',len(rep),
      'minimal side matrices',K,flush=True)
for t,M in enumerate(keys):
    print('min',t,'rows as 5-bit integers',[(M>>(5*i))&31 for i in range(5)],
          'representative',rep[M],flush=True)

# The matrix is equivariant under any permutation fixing color 0; therefore
# discarding a dominated matrix is sound simultaneously for every rim pattern.
def rows(t,a,b):
    p=[0,a,b,6-a-b,4]
    T=[0]*5
    for i in range(5):
        for j in range(5):
            if (keys[t]>>(5*i+j))&1: T[p[i]]|=1<<p[j]
    return T
@lru_cache(None)
def step(t,a,b,x):
    T=rows(t,a,b)
    return sum(1<<j for j in range(5) if any(x&(1<<i) and T[i]&(1<<j) for i in range(5)))

# Test a universal fixed coloring pattern and fixed seam quality, over every
# word of the given length, not just repetitions of a particular tile.
def fixed(p,seed):
    layer=[1<<seed]
    for a,b in zip(p,p[1:]+p[:1]):
        layer=minima(step(t,a,b,x) for x in layer for t in range(K))
    return all(x&(1<<seed) for x in layer)
for n in range(3,10):
    pats=[(1,2)+p for p in product((1,2,3),repeat=n-2)]
    pats=[p for p in pats if len(set(p))==3 and all(a!=b for a,b in zip(p,p[1:]+p[:1]))]
    good={i:[p for p in pats if fixed(p,i)] for i in range(5)}
    print('fixed pattern length',n,'patterns tested',len(pats),'universal by seed',
          [(i,len(v),v[0] if v else None) for i,v in good.items()],flush=True)

# If fixed patterns are too strong, let the rim pattern adapt to the word.
# Propagate exact sets of (current seam color, side quality, actual rim mask).
# A nonzero diagonal with mask 14 is sufficient for the ORIGINAL conjecture.
allstates=[(a,i,m) for a in range(1,4) for i in range(5)
           for m in (2,6,10,14) if m&(1<<a)]
num={s:j for j,s in enumerate(allstates)}
W=len(num); mask=(1<<W)-1
def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x-=b
T=[]
for t in range(K):
    rr=[]
    for a,i,m in allstates:
        rr.append(sum(1<<num[b,j,m|(1<<b)] for b in (1,2,3) if b!=a
                      for j in bits(step(t,a,b,1<<i))))
    T.append(rr)
@lru_cache(maxsize=200000)
def adv(t,x):
    z=0
    for i in bits(x): z|=T[t][i]
    return z
def pack(xs): return sum(x<<(W*i) for i,x in enumerate(xs))
def lift(t,x): return pack(adv(t,(x>>(W*i))&mask) for i in range(5))
start=pack(1<<num[1,i,2] for i in range(5))
acc=pack(1<<num[1,i,14] for i in range(5))
layer={start:()}; prior={}
for n in range(1,11):
    children={}
    for x,w in layer.items():
        for t in range(K): children.setdefault(lift(t,x),w+(t,))
    mins=minima(children); layer={x:children[x] for x in mins}
    fail=[x for x in mins if not x&acc]
    print('adaptive rim length',n,'children',len(children),'minima',len(mins),
          'failing minima',len(fail),'common successful seeds',
          [i for i in range(5) if all((x&acc)>>(W*i)&mask for x in mins)],flush=True)
    if n>=3 and fail:
        print('word failing ONLY the restricted rim test',layer[fail[0]],flush=True); break
    sig=frozenset(mins)
    if n>=3 and sig in prior:
        print('adaptive exact minimum antichain repeats at',prior[sig],n,flush=True); break
    if n>=3: prior[sig]=n
```
