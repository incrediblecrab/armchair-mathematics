```python
from itertools import combinations as cc, combinations_with_replacement as cr, permutations, product
from functools import lru_cache, reduce
from operator import and_
from collections import Counter
import time

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def graph(n,E):
    g=[0]*n
    for v,w in E:
        g[v]|=1<<w
        g[w]|=1<<v
    return tuple(g)
def add(g,m):
    return tuple(a|((m>>i&1)<<len(g)) for i,a in enumerate(g))+(m,)
def code(g,S):
    return sum((g[i]>>j&1)<<k for k,(i,j) in enumerate(cc(S,2)))

P=set()
B5=[set() for _ in range(1024)]
B4=[set() for _ in range(64)]
cycle=set()
for p in permutations(range(6)):
    if p[0]>p[-1]:continue
    g=graph(6,zip(p,p[1:]))
    P.add(code(g,range(6)))
    B5[code(g,range(5))].add(g[5]&31)
    if g[4]&32:B4[code(g,range(4))].add((g[4]&15,g[5]&15))
    cycle.add(code(graph(6,list(zip(p,p[1:]))+[(p[-1],p[0])]),range(6)))
paw={code(graph(4,[(0,1),(0,2),(0,3),(1,2)]),p) for p in permutations(range(4))}
assert (len(P),len(cycle),len(paw))==(360,60,12)

good={(7,25),(7,31),(7,59),(30,31),(30,47),(30,63),(31,7),(31,31),
      (31,42),(31,47),(31,62),(31,63),(63,31),(63,63)}
@lru_cache(None)
def images(m):
    e=list(cc(range(4),2))
    h=graph(4,[e[i] for i in bits(m)])
    return tuple(code(h,p) for p in permutations(range(4)))
@lru_cache(None)
def canonical(a,b):return min(zip(images(a),images(b)))

vac=[tuple(j for j in range(4) if j!=i) for i in range(4)]
R0=frozenset((vac[i],4+i) for i in range(4))
@lru_cache(None)
def planes(n):
    f=(1<<(1<<n))-1
    return [f//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
def groups(p,S,f):
    z=[f]
    for v in S:z=[a&~p[v] for a in z]+[a&p[v] for a in z]
    return z
@lru_cache(None)
def coord(n):
    C=list(cr(range(n),3))
    return C,{c:i for i,c in enumerate(C)}

class Model:
    def __init__(self,g):
        self.g=g
        n=self.n=len(g)
        p=planes(n)
        f=(1<<(1<<n))-1
        ok=p[0]|p[1]|p[2]|p[3]
        for S in cc(range(n),5):
            d=B5[code(g,S)]
            if d:
                z=groups(p,S,f)
                for b in d:ok&=~z[b]
        self.m=list(bits(ok))
        out=((1<<len(self.m))-1)<<n
        self.F=out|((1<<n)-1)
        con=[sum(1<<(n+j) for j,m in enumerate(self.m) if m>>v&1) for v in range(n)]
        nb=self.nb=[a|1<<i|con[i] for i,a in enumerate(g)]+[b|out for b in self.m]
        for S in cc(range(n),4):
            d=B4[code(g,S)]
            if d:
                z=groups(con,S,out)
                cut=[0]*16
                for a,b in d:cut[a]|=z[b]
                for i,b in enumerate(cut):
                    if b:
                        for j in bits(z[i]):nb[j]&=~b
        for j in range(n,len(nb)):nb[j]|=1<<j
        self.C,self.ix=coord(n)
        step=[tuple(bits(a|1<<i)) for i,a in enumerate(g)]
        self.mv=[tuple({self.ix[tuple(sorted(d))] for d in product(*(step[v] for v in c))}) for c in self.C]
        T=[self.F&~(nb[a]|nb[b]|nb[c]) for a,b,c in self.C]
        while 0 not in T:
            ds={}
            for b in set(T):
                z=0
                for v in bits(b):
                    z|=nb[v]
                    if z==self.F:break
                ds[b]=z
            D=[ds[b] for b in T]
            U=[reduce(and_,map(D.__getitem__,ms),b) for b,ms in zip(T,self.mv)]
            if T==U:break
            T=U
        self.T=T
        # A paw cannot dominate, by turn 13. A six-hole cannot dominate,
        # by the supplied dominating-C6 certificate. For either obstruction
        # a witness must be outside its CLOSED neighborhood.
        self.static=[]
        for d,codes in [(4,paw),(6,cycle)]:
            for S in cc(range(n),d):
                if code(g,S) not in codes:continue
                b=self.F
                for v in S:b&=~nb[v]
                if not b&((1<<n)-1):
                    self.static.append((b.bit_count(),0,S,b))

@lru_cache(120)
def bag(g):return Model(g)

def forbidden(g,R):
    h=code(g,range(4))
    cells=[[r for C,r in R if C==v] for v in vac]
    for vs in product(*cells):
        if len(set(vs))!=4:continue
        if not all(g[r]&15==1<<i for i,r in enumerate(vs)):continue
        t=code(g,vs)
        if any((g[r]&sum(1<<w for w in vs)).bit_count()==3 for r in vs):
            if canonical(h,t) not in good:return True
    return False

def options(g,R,extra=True):
    if forbidden(g,R):return None
    A=bag(g)
    T=A.T
    if 0 in T:return None
    need={}
    for C,r in R:
        i=A.ix[C]
        if not T[i]>>r&1:return None
        need[i]=need.get(i,0)|1<<r
    obs=set(A.static if extra else ())
    for C,r in R:
        for j in A.mv[A.ix[C]]:
            b=A.nb[r]&T[j]
            if not b&need.get(j,0):obs.add((b.bit_count(),1,A.C[j],b))
    for j,b in enumerate(T):
        if j not in need:obs.add((b.bit_count(),2,A.C[j],b))
    return sorted(obs)

def child(g,R,ob,v):
    _,kind,S,_=ob
    n=len(g)
    H=g if v<n else add(g,bag(g).m[v-n])
    return H,(R|{(S,min(n,v))} if kind else R)

def seed(key):
    a,b=key
    E=list(cc(range(4),2))
    return graph(8,[E[i] for i in bits(a)]+[(4+E[i][0],4+E[i][1]) for i in bits(b)]
                 +[(i,4+i) for i in range(4)])

def investigate(k,seconds):
    start=time.monotonic()
    stop=start+seconds
    g=seed(k)
    roots=options(g,R0)
    static=[(w,S,[bag(g).m[v-8] for v in bits(b)]) for w,t,S,b in roots if t==0]
    print("root",k,"unsatisfied paw/C6 counts",dict(Counter(len(S) for _,S,_ in static)),
          "smallest",static[:1],flush=True)
    stats=Counter()
    proven={}
    def dfs(G,R,depth,fan):
        if time.monotonic()>stop:return False
        if any(s<=R for s in proven.get(G,())):return True
        obs=options(G,R)
        if obs is None or (obs and obs[0][0]==0):
            stats["direct"]+=1
            proven.setdefault(G,[]).append(R)
            return True
        if not depth:return False
        # Try both a mobile move and an anticomplete-witness branch.
        best=obs[:fan]
        for kind in (0,1):
            L=[o for o in obs if o[1]==kind]
            if L and L[0] not in best:best=best+[L[0]]
        for ob in best:
            if time.monotonic()>stop:return False
            if ob[0]>12:continue
            if all(dfs(*child(G,R,ob,v),depth-1,1) for v in bits(ob[3])):
                stats["closed by "+("non-domination" if not ob[1] else "game")]+=1
                proven.setdefault(G,[]).append(R)
                return True
        return False

    for d in (1,2,3,4,5):
        if dfs(g,R0,d,7):
            return "EXCLUDED",d,dict(stats),round(time.monotonic()-start,1)
        if time.monotonic()>stop:break
    return "unresolved",dict(stats),round(time.monotonic()-start,1)

for k in [(7,31),(63,63),(63,31),(30,63),(30,31),(30,47),(31,63),
          (31,31),(31,7),(31,42),(31,47),(31,62),(7,25),(7,59)]:
    result=investigate(k,17)
    if result[0]=="EXCLUDED":good.remove(k)
    print(k,result,flush=True)
print("remaining",sorted(good))
```
