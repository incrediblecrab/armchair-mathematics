```python
from itertools import combinations as cc, permutations, product, combinations_with_replacement as cr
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
    for i,j in E:
        g[i]|=1<<j
        g[j]|=1<<i
    return tuple(g)
def add(g,m):
    return tuple(a|((m>>i&1)<<len(g)) for i,a in enumerate(g))+(m,)
def code(g,S):
    return sum((g[i]>>j&1)<<k for k,(i,j) in enumerate(cc(S,2)))

P=set()
B5=[set() for _ in range(1024)]
B4=[[set() for _ in range(64)] for _ in range(2)]
B3=[{} for _ in range(8)]
for p in permutations(range(6)):
    if p[0]>p[-1]:continue
    g=graph(6,zip(p,p[1:]))
    P.add(code(g,range(6)))
    B5[code(g,range(5))].add(g[5]&31)
    B4[g[4]>>5&1][code(g,range(4))].add((g[4]&15,g[5]&15))
    if (g[3]&48)==16 and g[4]&32:
        B3[code(g,range(3))].setdefault((g[3]&7,g[4]&7),set()).add(g[5]&7)
assert len(P)==360
@lru_cache(None)
def planes(n):
    f=(1<<(1<<n))-1
    return [f//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
def groups(p,S,f):
    z=[f]
    for v in S:
        z=[a&~p[v] for a in z]+[a&p[v] for a in z]
    return z

class Types:
    def __init__(self,g,both):
        n=self.n=len(g)
        p=planes(n)
        ok=p[0]|p[1]|p[2]|p[3]
        f=(1<<(1<<n))-1
        for S in cc(range(n),5):
            d=B5[code(g,S)]
            if d:
                z=groups(p,S,f)
                for i in d:ok&=~z[i]
        self.m=list(bits(ok))
        F=self.F=(1<<len(self.m))-1
        con=self.con=[sum(1<<j for j,m in enumerate(self.m) if m>>v&1) for v in range(n)]
        self.pair={}
        for e in ((0,1) if both else (1,)):
            nb=self.pair[e]=[F]*len(self.m)
            for S in cc(range(n),4):
                d=B4[e][code(g,S)]
                if d:
                    z=groups(con,S,F)
                    cut=[0]*16
                    for i,j in d:cut[i]|=z[j]
                    for i,b in enumerate(cut):
                        if b:
                            for j in bits(z[i]):nb[j]&=~b

def reqs():
    return [(tuple(j for j in range(4) if j!=i),4+i) for i in range(4)]

def pursuit(g,req):
    n=len(g)
    A=Types(g,False)
    F=(A.F<<n)|((1<<n)-1)
    nb=[g[i]|1<<i|A.con[i]<<n for i in range(n)]+[
        m|((b|1<<j)<<n) for j,(m,b) in enumerate(zip(A.m,A.pair[1]))]
    C=list(cr(range(n),3))
    ix={c:i for i,c in enumerate(C)}
    step=[tuple(bits(a|1<<i)) for i,a in enumerate(g)]
    mv=[tuple({ix[tuple(sorted(d))] for d in product(*(step[v] for v in c))}) for c in C]
    T=[F&~(nb[a]|nb[b]|nb[c]) for a,b,c in C]
    need=[(ix[c],r) for c,r in req]
    for t in range(1000):
        if 0 in T or any(not(T[i]>>r&1) for i,r in need):return t
        ds={}
        for b in set(T):
            z=0
            for v in bits(b):
                z|=nb[v]
                if z==F:break
            ds[b]=z
        D=[ds[b] for b in T]
        U=[reduce(and_,map(D.__getitem__,ms),b) for b,ms in zip(T,mv)]
        if U==T:return None
        T=U
    raise AssertionError

def flagtable(g):
    A=Types(g,True)
    n=len(g)
    tri=[]
    for S in cc(range(n),3):
        d=B3[code(g,S)]
        if not d:continue
        z=groups(A.con,S,A.F)
        tab=[[0]*8 for _ in range(8)]
        for (x,y),Z in d.items():
            tab[x][y]=sum(z[b] for b in Z)
        pat=[sum((m>>i&1)<<j for j,i in enumerate(S)) for m in A.m]
        tri.append((tab,pat))
    by={}
    for v in range(n):
        for w in bits(g[v]):
            by[v,w]=[]
    counts=Counter()
    for x,m in enumerate(A.m):
        for y in bits(A.pair[1][x]):
            # y,z are respectively the middle and last vertices of x-y-z.
            Z=A.pair[0][x]&A.pair[1][y]
            if not Z:continue
            for tab,pat in tri:
                Z&=~tab[pat[x]][pat[y]]
                if not Z:break
            if not Z:continue
            for w in bits(m&~A.m[y]):
                for v in bits(g[w]&~(m|A.m[y])):
                    b=Z&~(A.con[w]|A.con[v])
                    if b:
                        by[v,w].append((x,y,b))
                        counts[v,w]+=b.bit_count()
    return A,by,counts

def roots():
    R={}
    for s in (1,2):
        A,B=tuple(range(s)),tuple(range(s,4))
        h=list(cc(A,2))+list(cc(B,2))
        t=list(cc(range(1,4),2))
        ps=[p for p in permutations(range(4)) if p[0]==0 and set(p[:s])==set(A)]
        for H,T in product(range(1<<len(h)),range(8)):
            e=[h[j] for j in bits(H)]
            u=[t[j] for j in bits(T)]
            def im(E,p,L):
                return sum(1<<L.index(tuple(sorted((p[i],p[j])))) for i,j in E)
            if (H,T)!=min((im(e,p,h),im(u,p,t)) for p in ps): continue
            g=graph(8,list(product(A,B))+e+[(i,4+i) for i in range(4)]
                    +[(4,j) for j in (5,6,7)]+[(4+i,4+j) for i,j in u])
            if not any(code(g,S) in P for S in cc(range(8),6)):
                R.setdefault(g,[]).append((s,H,T))
    return R

# For each named oriented edge vw, minimality requires an induced v-w-x-y-z.
# The path witnesses may be taken fresh for this local test: true twins of
# existing witnesses copy their incidences, and preserve P6-freeness and evasion.
R=roots()
start=time.monotonic()
queue=[]
for g,lab in R.items():
    A,by,c=flagtable(g)
    edge=min(by,key=lambda e:(c[e],e))
    flags=[(A.m[x],A.m[y],A.m[z]) for x,y,b in by[edge] for z in bits(b)]
    assert len(flags)==c[edge]
    queue.append((len(flags),lab,edge,flags,g))
    print("minimum directed-depth flag count",lab,edge,len(flags),flush=True)
for size,lab,(v,w),flags,g in sorted(queue):
    if time.monotonic()-start>235: break
    if size>2400:continue
    hist=Counter()
    survivor=None
    for x,y,z in flags:
        H=add(add(add(g,x),y+256),z+512)
        assert not any(code(H,S) in P for S in cc(range(11),6))
        assert code(H,(v,w,8,9,10))==sum(1<<i for i,e in enumerate(cc(range(5),2)) if e[1]==e[0]+1)
        result=pursuit(H,reqs())
        hist[result]+=1
        if result is None:
            survivor=(x,y,z)
            break
        if time.monotonic()-start>250:break
    print("depth plus vacancy/pursuit",lab,"tried",sum(hist.values()),"of",size,
          "loss rounds",dict(hist),"first unresolved triple",survivor,flush=True)
print("elapsed",round(time.monotonic()-start,1))
```
