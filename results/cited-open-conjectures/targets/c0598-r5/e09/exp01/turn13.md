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
B4=[set() for _ in range(64)]
for path in permutations(range(6)):
    if path[0]<path[-1]:
        g=graph(6,zip(path,path[1:]))
        P.add(code(g,range(6)))
        B5[code(g,range(5))].add(g[5]&31)
        if g[4]&32:B4[code(g,range(4))].add((g[4]&15,g[5]&15))
assert len(P)==360
def free(g):return not any(code(g,S) in P for S in cc(range(len(g)),6))
def seed(s,h,t):
    A,B=tuple(range(s)),tuple(range(s,4))
    H=list(cc(A,2))+list(cc(B,2))
    E=list(cc((5,6,7),2))
    return graph(8,list(product(A,B))+[(i,4+i) for i in range(4)]
                 +[(4,i) for i in (5,6,7)]+[H[i] for i in bits(h)]+[E[i] for i in bits(t)])
qs=list(permutations(range(4)))
@lru_cache(None)
def perm6(h):
    E=list(cc(range(4),2))
    g=graph(4,[E[i] for i in bits(h)])
    return tuple(code(g,p) for p in qs)
def canon(h,t):
    return min(zip(perm6(h),perm6(t)))
def key(g):
    return canon(code(g,range(4)),code(g,range(4,8)))
bad={key(seed(*l)) for l in [(1,0,0),(1,0,7),(1,1,6),(1,1,7),(1,3,4),
                              (1,7,1),(2,0,0),(2,0,4),(2,2,1),(2,2,4)]}
shape=[(1,0),(1,1),(1,3),(1,7),(2,0),(2,1),(2,3)]
E=list(cc(range(4),2))
R0=frozenset((tuple(j for j in range(4) if j!=i),4+i) for i in range(4))
vac=[tuple(j for j in range(4) if j!=i) for i in range(4)]
roots={}
needed={}
for s,h in shape:
    q=seed(s,h,0)
    for i in range(4):
        row=set()
        for t in range(64):
            H=graph(8,[e for e in E if q[e[0]]>>e[1]&1]+[(j,4+j) for j in range(4)]
                    +[(4+a,4+b) for j,(a,b) in enumerate(E) if t>>j&1])
            if (H[4+i]>>4).bit_count()!=3 or not free(H):continue
            k=key(H)
            roots.setdefault(k,H)
            row.add(k)
        needed[s,h,i]=row

@lru_cache(None)
def planes(n):
    f=(1<<(1<<n))-1
    return [f//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
def groups(p,S,f):
    z=[f]
    for v in S:z=[a&~p[v] for a in z]+[a&p[v] for a in z]
    return z
@lru_cache(None)
def coords(n):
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
        self.C,self.ix=coords(n)
        step=[tuple(bits(a|1<<i)) for i,a in enumerate(g)]
        self.mv=[tuple({self.ix[tuple(sorted(d))] for d in product(*(step[v] for v in c))}) for c in self.C]
        self.T=[self.F&~(nb[a]|nb[b]|nb[c]) for a,b,c in self.C]
    def close(self,T,req):
        while 0 not in T and all(T[i]>>r&1 for i,r in req):
            ds={}
            for b in set(T):
                z=0
                for v in bits(b):
                    z|=self.nb[v]
                    if z==self.F:break
                ds[b]=z
            D=[ds[b] for b in T]
            U=[reduce(and_,map(D.__getitem__,ms),b) for b,ms in zip(T,self.mv)]
            if T==U:return T
            T=U
        return None

@lru_cache(120)
def model(g):return Model(g)

def forbidden(g,R):
    colors=[[r for C,r in R if C==vac[i] and r>=4] for i in range(4)]
    h=code(g,range(4))
    return any(canon(h,code(g,S)) in bad for S in product(*colors))

def step(g,R):
    if forbidden(g,R):return None
    A=model(g)
    rr=[(A.ix[C],r) for C,r in sorted(R)]
    T=A.close(A.T,rr)
    if T is None:return None
    supported={}
    for i,r in rr:supported[i]=supported.get(i,0)|1<<r
    obs=set()
    for i,r in rr:
        for j in A.mv[i]:
            b=A.nb[r]&T[j]
            if not b&supported.get(j,0):obs.add((j,b))
    for j,b in enumerate(T):
        if not b&supported.get(j,0):obs.add((j,b))
    n=len(g)
    return A,sorted(((b.bit_count(),(b&((1<<n)-1)).bit_count(),A.C[j],b)
                     for j,b in obs))

def child(A,R,C,v):
    n=A.n
    return ((A.g,R|{(C,v)}) if v<n else
            (add(A.g,A.m[v-n]),R|{(C,n)}))

def prove(g,R,stop,depth,fan):
    if time.monotonic()>stop:return False
    ans=step(g,R)
    if ans is None:return True
    if not depth:return False
    A,obs=ans
    for _,_,C,b in obs[:fan]:
        if all(prove(*child(A,R,C,v),stop,depth-1,1) for v in bits(b)):
            return True
    return False

def display():
    for s,h in shape:
        print("split/within",s,h,"unresolved star types by vacancy",
              [len(needed[s,h,i]-bad) for i in range(4)],
              "of",[len(needed[s,h,i]) for i in range(4)],flush=True)

print("distinct unrooted colored star flags",len(roots),"previous exclusions",len(bad))
display()
start=time.monotonic()
for depth,fan,per in [(1,12,1.3),(2,8,2.4),(3,6,3.8),(4,5,4.0)]:
    unknown=set(roots)-bad
    def priority(k):
        return min(len(S-bad) for S in needed.values() if k in S)
    for k in sorted(unknown,key=lambda x:(priority(x),x)):
        stop=min(start+255,time.monotonic()+per)
        if time.monotonic()>=start+255:break
        if prove(roots[k],R0,stop,depth,fan):
            bad.add(k)
            print("new exclusion (Q-mask, private-mask), canonical",k,"depth",depth,flush=True)
    print("depth",depth,"excluded",len(bad),"elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()>=start+255:break
display()
print("remaining canonical flags",sorted(set(roots)-bad))
```
