```python
import itertools as I
from collections import Counter
from functools import lru_cache
import time
import numpy as np

start = time.monotonic()
cycle = (34, 5, 10, 20, 40, 17)
root = (1, 2, 3)
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def append(g,m):
    return tuple(s | (((m>>i)&1)<<len(g)) for i,s in enumerate(g)) + (m,)

# Independent P6 oracle: degrees AND connectivity of the six-set.
pairs = list(I.combinations(range(6),2))
P6 = np.zeros(32768,dtype=bool)
for code in range(32768):
    if code.bit_count()!=5: continue
    a=[0]*6
    for t in bits(code):
        i,j=pairs[t]
        a[i]|=1<<j
        a[j]|=1<<i
    if sorted(s.bit_count() for s in a)!=[1,1,2,2,2,2]: continue
    z=1
    while True:
        t=z
        for j in bits(z): t|=a[j]
        if z==t: break
        z=t
    P6[code]=(z==63)
assert P6.sum()==360
pi={t:i for i,t in enumerate(pairs)}

@lru_cache(maxsize=256)
def singles(g):
    ms=np.arange(1<<len(g),dtype=np.int32)
    keep=np.ones(len(ms),bool)
    for vs in I.combinations(range(len(g)),5):
        old=sum(1<<pi[i,j] for i,j in I.combinations(range(5),2)
                if (g[vs[i]]>>vs[j])&1)
        new=sum(((ms>>u)&1)<<pi[i,5] for i,u in enumerate(vs))
        keep &= ~P6[old|new]
    return tuple(map(int,ms[keep]))

class Solver:
    def __init__(self,g):
        self.k=k=len(g)
        ms=np.array(singles(g),dtype=np.int32)
        edges=np.ones((len(ms),len(ms)),bool)
        for vs in I.combinations(range(k),4):
            old=sum(1<<pi[i,j] for i,j in I.combinations(range(4),2)
                    if g[vs[i]]>>vs[j]&1)
            p=sum(((ms>>u)&1)<<pi[i,4] for i,u in enumerate(vs))
            q=sum(((ms>>u)&1)<<pi[i,5] for i,u in enumerate(vs))
            edges &= ~P6[(1<<pi[4,5])|old|p[:,None]|q[None,:]]
        ms=list(map(int,ms))
        self.enc=[sum(1<<(k+i) for i,m in enumerate(ms) if m&63==t)
                  for t in range(64)]
        nb=[(s|1<<j)|sum(1<<(k+i) for i,m in enumerate(ms) if m&(1<<j))
            for j,s in enumerate(g)]
        for i,m in enumerate(ms):
            nb.append(m|(1<<(k+i))|sum(1<<(k+int(j)) for j in np.flatnonzero(edges[i])))
        self.tabs=[]
        for i in range(0,len(nb),8):
            tab=[0]*256
            for z in range(1,256):
                j=i+(z&-z).bit_length()-1
                tab[z]=tab[z&(z-1)]|(nb[j] if j<len(nb) else 0)
            self.tabs.append(tab)
        cs=list(I.combinations_with_replacement(range(k),3))
        ix={c:i for i,c in enumerate(cs)}
        self.root=ix[root]
        self.safe=[((1<<len(nb))-1)&~(nb[i]|nb[j]|nb[l]) for i,j,l in cs]
        self.moves=[tuple(sorted({ix[tuple(sorted(t))] for t in I.product(*(
            bits(g[u]|1<<u) for u in c))})) for c in cs]
        self.cache={}
    def survive(self,support,d):
        key=support,d
        if key in self.cache:return self.cache[key]
        live=(1<<self.k)-1
        for m in bits(support):live |= self.enc[m]
        W=[s&live for s in self.safe]
        for j in range(1,d+1):
            dil={}
            for w in set(W):
                z=w; u=0
                for tab in self.tabs:
                    u|=tab[z&255]
                    z>>=8
                    if not z:break
                dil[w]=u
            R=[dil[w] for w in W]
            if j==d:
                ans=bool(W[self.root]&32) and all(R[i]&32 for i in self.moves[self.root])
                break
            V=[]
            for w,ds in zip(W,self.moves):
                for i in ds:
                    w &= R[i]
                    if not w:break
                V.append(w)
            W=V
            if not W[self.root]&32:
                ans=False
                break
        self.cache[key]=bool(ans)
        return bool(ans)

game=lru_cache(maxsize=160)(Solver)
domain=singles(cycle)
X=[m for m in domain if m&14==2]
Y=[m for m in domain if m&14==8]
assert all(m&49 for m in X+Y)
other=sum(1<<m for m in domain if m not in X+Y)
print("cycle data:",len(domain),X,Y,flush=True)

# Name actual vertices with prescribed cycle masks. The 5 noncycle
# exclusives are a MULTISET, not just a set. Once the last copy of
# a mask is named, do not allow an unnamed robber of that mask.
@lru_cache(maxsize=7000)
def extensions(g,m):
    return tuple(append(g,s) for s in singles(g) if s&63==m)
@lru_cache(maxsize=7000)
def graphs_for(names):
    if not names: return (cycle,)
    return tuple(q for g in graphs_for(names[:-1]) for q in extensions(g,names[-1]))

def is_clear(multi,names,d):
    rest=list(multi)
    for a in names:
        if a in X or a in Y:rest.remove(a)
    allow=other | sum(1<<m for m in set(rest))
    return not any(game(g).survive(allow,d) for g in graphs_for(names))

for sx,sy in ((5,2),(4,3)):
    multis=[tuple(sorted(x+y)) for x,y in I.product(
        I.combinations_with_replacement(X,sx-1),I.combinations_with_replacement(Y,sy-1))]
    todo=multis
    print("split",sx,sy,"exclusive multiset count",len(todo),flush=True)
    for k in range(4):
        left=[]
        usage=Counter()
        for idx,m in enumerate(todo):
            if time.monotonic()-start>215:
                left.extend(todo[idx:]);break
            opts=sorted(set(I.combinations(m,k)),key=lambda t:(len(graphs_for(t)),t))
            for t in opts:
                if is_clear(m,t,3):
                    usage[t]+=1
                    break
            else:left.append(m)
        print("  W3: named",k,"cleared",len(todo)-len(left),"left",len(left),
              "successful nonempty anchors",dict(usage) if k else {},
              "elapsed",round(time.monotonic()-start,2),flush=True)
        todo=left
        if not todo:break
    # Zero exists under the stated mixed gateway condition. If needed,
    # use it as one extra named vertex; no common witness is assumed.
    if todo and time.monotonic()-start<225:
        left=[]
        for idx,m in enumerate(todo):
            if time.monotonic()-start>245:
                left.extend(todo[idx:]);break
            opts=sorted({tuple(sorted((0,)+s)) for k in range(3)
                         for s in I.combinations(m,k)},key=lambda t:(len(t),len(graphs_for(t)),t))
            if not any(is_clear(m,t,3) for t in opts):left.append(m)
        print("  additionally naming a zero: cleared",len(todo)-len(left),"left",len(left),flush=True)
        todo=left
    print("  W3 unresolved exclusive multisets",todo[:40],flush=True)

# Test the independent implementation against a concrete graph using
# labeled ordered cop moves, with no typerelaxation and no fixed guards.
masks=[0,1,2,4,8,17,0,106,90,108,34,34,34,916,916,24872,24872,
       106129,106129,896,942186,647258,647258]
g=()
for m in masks:g=append(g,m)
N=[s|1<<i for i,s in enumerate(g)]
n=len(g); allv=(1<<n)-1
cs=list(I.combinations_with_replacement(range(n),3));ix={c:i for i,c in enumerate(cs)}
moves=[{ix[tuple(sorted(t))] for t in I.product(*(bits(N[i]) for i in c))} for c in cs]
W=[allv&~(N[i]|N[j]|N[k]) for i,j,k in cs]
def dilation(s):
    z=s
    for i in bits(s):z|=g[i]
    return z
hist=[]; rows=[]
while True:
    rows.append(W[ix[root]]); hist.append((sum(bool(w) for w in W),sum(w.bit_count() for w in W)))
    R=[dilation(w) for w in W];V=[]
    for w,ds in zip(W,moves):
        for i in ds:
            w &= R[i]
            if not w:break
        V.append(w)
    if V==W:break
    W=V
bad=0
for vs in I.combinations(range(n),6):
    code=sum(1<<t for t,(i,j) in enumerate(pairs) if g[vs[i]]&(1<<vs[j]))
    bad+=int(P6[code])
print("concrete n=23, split (4,3): P6 count",bad,"of",len(list(I.combinations(range(n),6))),
      "root masks",rows,"nonempty rows / robber states",hist,"of",len(cs),"rows",flush=True)
```
