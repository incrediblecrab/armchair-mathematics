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
def make(a,b):
    E=list(cc(range(4),2))
    return graph(8,[E[i] for i in bits(a)]+[(4+E[i][0],4+E[i][1]) for i in bits(b)]
                 +[(i,4+i) for i in range(4)])
P=set()
B5=[set() for _ in range(1024)]
B4=[set() for _ in range(64)]
cycle=set()
for path in permutations(range(6)):
    if path[0]>path[-1]:continue
    g=graph(6,zip(path,path[1:]))
    P.add(code(g,range(6)))
    B5[code(g,range(5))].add(g[5]&31)
    if g[4]&32:B4[code(g,range(4))].add((g[4]&15,g[5]&15))
    cycle.add(code(graph(6,list(zip(path,path[1:]))+[(path[0],path[-1])]),range(6)))
ps=list(permutations(range(4)))
@lru_cache(None)
def images(m):
    E=list(cc(range(4),2))
    return tuple(code(graph(4,[E[i] for i in bits(m)]),p) for p in ps)
@lru_cache(None)
def canon(a,b):return min(zip(images(a),images(b)))
good={(7,31),(30,47),(31,7),(31,31)}
def viable(a):
    stars=[b for b in range(64) if canon(a,b) in good]
    E=list(cc(range(4),2))
    inc=[sum(1<<j for j,e in enumerate(E) if i in e) for i in range(4)]
    return [sum((b&c)==c for b in stars) for c in inc]
shapes=(7,15,30,31,63)
def refresh():
    banned={b for a in shapes if not all(viable(a)) for b in images(a)}
    print("available centered flags per vacancy",{a:viable(a) for a in shapes},flush=True)
    return banned
banned=refresh()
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
@lru_cache(1200)
def types(g):
    n=len(g)
    f=(1<<(1<<n))-1
    p=planes(n)
    ok=p[0]|p[1]|p[2]|p[3]
    for S in cc(range(n),5):
        d=B5[code(g,S)]
        if d:
            z=groups(p,S,f)
            for b in d:ok&=~z[b]
    return tuple(bits(ok))
@lru_cache(1000)
def static(g):
    n=len(g)
    m=types(g)
    out={}
    for d,cs in [(3,None),(4,banned),(6,cycle)]:
        for S in cc(range(n),d):
            if cs is not None and code(g,S) not in cs:continue
            u=sum(1<<v for v in S)
            cover=u
            for v in S:cover|=g[v]
            if cover!=(1<<n)-1:continue
            opts=tuple(a for a in m if not a&u)
            if not opts:return [(0,S,opts)]
            if opts not in out:out[opts]=(len(opts),S,opts)
    return sorted(out.values())
@lru_cache(None)
def coords(n):
    C=list(cr(range(n),3))
    return C,{c:i for i,c in enumerate(C)}
class Model:
    def __init__(self,g):
        self.g=g
        n=self.n=len(g)
        self.m=list(types(g))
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
        self.C,self.ix=coords(n)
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
@lru_cache(120)
def bag(g):return Model(g)

def forbidden(g,R):
    h=code(g,range(4))
    cells=[[r for C,r in R if C==v] for v in vac]
    for vs in product(*cells):
        t=code(g,vs)
        if any((g[r]&sum(1<<w for w in vs)).bit_count()==3 for r in vs):
            if canon(h,t) not in good:return True
    return False

def dfs_root(k,seconds):
    start=time.monotonic()
    stop=start+seconds
    proven={}
    stats=Counter()
    def memo(g,R,text):
        proven.setdefault(g,[]).append(R)
        stats[text]+=1
        return True
    def dfs(g,R,d,fan):
        if time.monotonic()>=stop:return False
        if any(a<=R for a in proven.get(g,())):return True
        if forbidden(g,R):return memo(g,R,"flag")
        st=static(g)
        if st and st[0][0]==0:return memo(g,frozenset(),"domination")
        A=bag(g)
        rr=[(A.ix[C],r) for C,r in R]
        if 0 in A.T:return memo(g,frozenset(),"opening")
        for i,r in rr:
            if not A.T[i]>>r&1:return memo(g,frozenset({(A.C[i],r)}),"required")
        if not d:return False
        done={}
        for i,r in rr:done[i]=done.get(i,0)|1<<r
        obs={(w,0,S,ms) for w,S,ms in st if w<=12}
        def put(j,b):
            if b&done.get(j,0) or b.bit_count()>12:return
            opts=tuple(v if v<A.n else ~A.m[v-A.n] for v in bits(b))
            obs.add((len(opts),1,A.C[j],opts))
        for i,r in rr:
            for j in A.mv[i]:put(j,A.nb[r]&A.T[j])
        for j,b in enumerate(A.T):put(j,b)
        obs=sorted(obs)
        preferred=obs[:fan]
        for t in (0,1):
            o=next((x for x in obs if x[1]==t),None)
            if o is not None and o not in preferred:preferred.append(o)
        for w,t,S,ms in preferred:
            if time.monotonic()>=stop:return False
            def descend(v):
                if not t:return dfs(add(g,v),R,d-1,2)
                H=g if v>=0 else add(g,~v)
                return dfs(H,R|{(S,v if v>=0 else len(g))},d-1,2)
            if all(descend(v) for v in ms):
                if g==G:print("closing root obligation",k,t,S,ms,flush=True)
                return memo(g,R,("exhausted",t,len(g)))
        return False
    G=make(*k)
    for depth in (1,2,3,4,5,6,7,8):
        if dfs(G,R0,depth,12):return "EXCLUDED",depth,dict(stats)
        if time.monotonic()>=stop:break
    return "unresolved",dict(stats)

for k in [(7,31),(30,47)]:
    t=time.monotonic()
    ans=dfs_root(k,115)
    print(k,ans,"elapsed",round(time.monotonic()-t,1),flush=True)
    if ans[0]=="EXCLUDED":
        good.remove(k)
        banned=refresh()
        static.cache_clear()
```
