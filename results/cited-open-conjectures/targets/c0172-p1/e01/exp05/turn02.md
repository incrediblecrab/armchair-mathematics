```python
from collections import defaultdict, deque, Counter
from itertools import permutations
from functools import lru_cache
import numpy as np

def faces(F):
    return tuple(sorted(tuple(sorted(f)) for f in F))

def incidence(F):
    d = defaultdict(list)
    for a,b,c in F:
        for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
            d[min(i,j),max(i,j)].append(k)
    return d

def orbit(F,I):
    n = max(map(max,F))+1
    maps = []
    for p in permutations(I):
        m = list(range(n))
        for i,j in zip(I,p): m[i] = j
        maps.append(m)
    def canon(F):
        if len(maps)==1: return faces(F)
        return min(faces(tuple(m[v] for v in f) for f in F) for m in maps)
    base=canon(F); seen={base}; q=deque([base])
    while q:
        F=q.popleft()
        yield F
        d=incidence(F)
        for (u,v),opp in d.items():
            if len(opp)!=2: continue
            a,b=opp
            if (min(a,b),max(a,b)) in d: continue
            old=faces(((a,u,v),(b,u,v)))
            G=canon((set(F)-set(old))|{(u,a,b),(v,a,b)})
            if G not in seen: seen.add(G); q.append(G)

def fan(b,center=False):
    cycle=[0,1,*range(3,b),2]
    if center: return [(b,cycle[i-1],cycle[i]) for i in range(b)]
    return [(0,cycle[i],cycle[i+1]) for i in range(1,b-1)]

octF=[(0,1,5),(0,5,6),(0,6,2),(2,6,4),(2,4,1),(1,4,5),(4,5,6),(1,2,3)]
families=[('O',octF,(4,5,6)),('H',fan(7),()),('H+',fan(7,True),(7,)),('8',fan(8),())]
pc=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
@lru_cache(None)
def cube(n):
    k=np.arange(4**(n-1),dtype=np.uint32)
    c=np.array([k*0]+[(k>>(2*i))&3 for i in range(n-1)],dtype=np.uint8)
    return c,np.uint8(1)<<c

def records(F):
    n=max(map(max,F))+1; c,b=cube(n); adj=[[] for _ in range(n)]
    for u,v in incidence(F): adj[u].append(v); adj[v].append(u)
    m=[np.bitwise_or.reduce(b[s],axis=0) for s in adj]
    ok=np.ones(c.shape[1],dtype=bool)
    for v in range(3,n): ok &= pc[m[v]]>=min(3,len(adj[v]))
    v=(c[1].astype(np.uint32)|(c[2].astype(np.uint32)<<2)|
       (m[1].astype(np.uint32)<<4)|(m[2].astype(np.uint32)<<8)|(m[0].astype(np.uint32)<<12))
    return np.unique(v[ok]).tolist()

# Every seam neighborhood contains h of color 0. Its quality is either
# "only 0", "0 plus j", or TOP (already satisfied). Outputs can be weakened:
# this preserves exactly the existential acceptance language under mask union.
qualities=(1,3,5,9,15)
hquals=tuple(m for m in range(16) if m.bit_count()<3)+(15,)
def sat(m): return 15 if m.bit_count()>=3 else m
def weak(m,domain):
    return [i for i,t in enumerate(domain) if m&t==t]
@lru_cache(None)
def outbits(r,b,h):
    return sum(1<<((5*r+i)*len(hquals)+j) for i in weak(b,qualities) for j in weak(h,hquals))

def matrix(rec):
    rows=[0]*20
    for v in rec:
        l=v&3; r=(v>>2)&3; a=sat((v>>4)&15); b=sat((v>>8)&15); h=sat(v>>12)
        out=outbits(r,b,h)
        for i,q in enumerate(qualities):
            if (q|a).bit_count()>=3: rows[5*l+i]|=out
    return tuple(rows)

def minima_int(items):
    result=[]
    for x in sorted(set(items),key=int.bit_count):
        if not any((y&x)==y for y in result): result.append(x)
    return result

W=20*len(hquals)
alphabet={}; famkeys=defaultdict(set)
for name,F,I in families:
    for G in orbit(F,I):
        T=matrix(records(G))
        key=sum(row<<(W*i) for i,row in enumerate(T))
        alphabet.setdefault(key,(name,G,T))
        famkeys[name].add(key)
    print(name,'distinct downward transfer matrices',len(famkeys[name]),
          'undominated',len(minima_int(famkeys[name])),flush=True)
keys=minima_int(alphabet)
print('combined matrices',len(alphabet),'undominated',len(keys),
      'representative families',Counter(alphabet[k][0] for k in keys),flush=True)

# For paths starting with seam color 1, the hub has already seen 1.
# Its exact unsatisfied masks can then only be 2,3,6,10. Allow weakening
# but never introduce a new actual color; 15 denotes success, not four colors.
H=(2,3,6,10,15)
S=20*len(H)
def setbits(x):
    while x:
        a=x&-x; yield a.bit_length()-1; x-=a

def lift(T):
    rows=[]
    for v in range(20):
        outs=[divmod(t,len(hquals)) for t in setbits(T[v])]
        for h in H:
            row=0
            for w,j in outs:
                e=sat(h|hquals[j])
                for i in weak(e,H): row|=1<<(5*w+i)
            rows.append(row)
    return tuple(rows)
Ts=[lift(alphabet[k][2]) for k in keys]

# Four simultaneous initial qualities suffice by the 2<->3 symmetry with
# starting seam color 1. A diagonal hit must return to the SAME initial
# color, meet its incoming quality and have accumulated hub TOP.
starts=(0,1,2,4)
start=tuple(1<<(5*(5+i)) for i in starts)
accept=tuple(1<<(5*(5+i)+4) for i in starts)
def pack(rows): return sum(x<<(S*i) for i,x in enumerate(rows))
mask=(1<<S)-1
@lru_cache(maxsize=150000)
def step_row(t,x):
    res=0
    for j in setbits(x): res|=Ts[t][j]
    return res
def step(t,x):
    return pack(tuple(step_row(t,(x>>(S*i))&mask) for i in range(4)))
acc=pack(accept)

# Exact-length antichains. Replacing a matrix or reachable subset by a
# smaller attainable one is sound for finding any word that fails closure.
layer={pack(start):()}; prior={}; sizecap=50000
for n in range(1,21):
    child={}
    for x,word in layer.items():
        for t in range(len(Ts)):
            y=step(t,x)
            if y not in child: child[y]=word+(t,)
    if len(child)>sizecap:
        print('layer cap',n,len(child),flush=True); break
    mins=minima_int(child)
    layer={x:child[x] for x in mins}
    fails=[x for x in mins if not x&acc]
    print('length',n,'distinct children',len(child),'minimal',len(mins),
          'failing minimal',len(fails),'min accepting diagonals',
          min((x&acc).bit_count() for x in mins),flush=True)
    if n>=3 and fails:
        word=layer[fails[0]]
        print('failed with first seam fixed at 1:',word)
        for t in set(word): print('tile',t,alphabet[keys[t]][:2])
        break
    sig=frozenset(mins)
    if n>=3 and sig in prior:
        print('exact antichain repeats at',prior[sig],n,'period',n-prior[sig],flush=True); break
    if n>=3: prior[sig]=n
```
