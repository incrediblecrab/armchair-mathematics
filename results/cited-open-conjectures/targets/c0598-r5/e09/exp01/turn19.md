```python
from itertools import combinations as cc, combinations_with_replacement as cr, permutations, product
from functools import lru_cache, reduce
from operator import and_
from collections import Counter
import time, hashlib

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
def code(g,S):
    return sum((g[i]>>j&1)<<k for k,(i,j) in enumerate(cc(S,2)))
def add(g,m):
    return tuple(a|((m>>i&1)<<len(g)) for i,a in enumerate(g))+(m,)

# Generate the forbidden tables independently, by degrees and connectivity
# on all 32768 labeled simple six-vertex graphs rather than by listing paths.
E6=list(cc(range(6),2))
P=set()
B4=[set() for _ in range(64)]
B5=[set() for _ in range(1024)]
for m in range(1<<15):
    if m.bit_count()!=5:continue
    g=graph(6,[E6[j] for j in bits(m)])
    if sorted(x.bit_count() for x in g)!=[1,1,2,2,2,2]:continue
    reach=1
    for _ in range(5):
        old=reach
        for v in bits(old):reach|=g[v]
    if reach!=63:continue
    P.add(m)
    B5[code(g,range(5))].add(g[5]&31)
    if g[4]&32:B4[code(g,range(4))].add((g[4]&15,g[5]&15))
assert len(P)==360
E=list(cc(range(4),2))
def seed(a,b):
    return graph(8,[E[j] for j in bits(a)]+[(4+E[j][0],4+E[j][1]) for j in bits(b)]
                 +[(i,i+4) for i in range(4)])
@lru_cache(None)
def images(m):
    h=graph(4,[E[j] for j in bits(m)])
    return tuple(code(h,p) for p in permutations(range(4)))
@lru_cache(None)
def canon(a,b):return min(zip(images(a),images(b)))
shapes=set()
for a in range(64):
    h=graph(4,[E[j] for j in bits(a)])
    if any(all(h[v]>>w&1 for v,w in product(S,set(range(4))-set(S)))
           for s in (1,2) for S in cc(range(4),s)):
        shapes.add(min(images(a)))
assert shapes=={7,15,30,31,63}
flags={}
for a in sorted(shapes):
    for i in range(4):
        inc=sum(1<<j for j,e in enumerate(E) if i in e)
        flags[a,i]={canon(a,b) for b in range(64) if b&inc==inc
                    and all(code(seed(a,b),S) not in P for S in cc(range(8),6))}
assert len(set.union(*flags.values()))==36
vac=[tuple(j for j in range(4) if j!=i) for i in range(4)]
R0=frozenset((vac[i],4+i) for i in range(4))

@lru_cache(None)
def planes(n):
    f=(1<<(1<<n))-1
    return [f//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
def groups(p,S,f):
    z=[f]
    for v in S:z=[b&~p[v] for b in z]+[b&p[v] for b in z]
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
        self.mv=[tuple(sorted({self.ix[tuple(sorted(d))] for d in product(*(step[v] for v in c))})) for c in self.C]
        self.T=self.close([self.F&~(nb[a]|nb[b]|nb[c]) for a,b,c in self.C],())
    def close(self,T,rr):
        while 0 not in T and all(T[i]>>r&1 for i,r in rr):
            cache={}
            for b in set(T):
                z=0
                for v in bits(b):
                    z|=self.nb[v]
                    if z==self.F:break
                cache[b]=z
            D=[cache[b] for b in T]
            U=[reduce(and_,map(D.__getitem__,ms),b) for b,ms in zip(T,self.mv)]
            if T==U:return T
            T=U
        return None
    def static(self):
        obs={}
        for d in (3,4):
            for S in cc(range(self.n),d):
                if d==4 and code(self.g,S) not in banned:continue
                b=self.F
                for v in S:b&=~self.nb[v]
                if not b&((1<<self.n)-1):obs.setdefault(b,S)
        return obs
@lru_cache(120)
def bag(g):return Model(g)

def lift(x,fib):
    z=0
    for v in bits(x):z|=fib[v]
    return z
def sieve(M):
    n=M.n
    T=M.T
    idx={m:n+j for j,m in enumerate(M.m)}
    alive=M.F
    kids={}
    req=[(M.ix[c],r) for c,r in R0]
    for j,m in enumerate(M.m,n):
        A=Model(add(M.g,m))
        rr=[(A.ix[c],r) for c,r in R0]
        st=tuple(A.static())
        if A.T is None or any(not A.T[i]>>r&1 for i,r in rr) or 0 in st:
            alive&=~(1<<j)
            continue
        fib=[1<<i if i<n else 0 for i in range(n+len(M.m))]
        fib[j]=1<<n
        for v,b in enumerate(A.m,n+1):fib[idx[b&((1<<n)-1)]]|=1<<v
        kids[j]=A,rr,st,fib,A.T
    I=[coords(n+1)[1][c] for c in M.C]
    t=0
    while True:
        t+=1
        U=[b&alive for b in T]
        for j,(A,rr,st,fib,W) in kids.items():
            for i,k in enumerate(I):
                if not W[k]>>n&1:U[i]&=~(1<<j)
        T=M.close(U,req)
        if T is None or any(not b&alive for b in M.static()):
            return None,alive,t
        changed=False
        for j,(A,rr,st,fib,W) in list(kids.items()):
            X=lift(alive,fib)
            V=None
            if all(b&X for b in st):
                V=[b&X for b in W]
                cache={}
                for i,k in enumerate(I):
                    if T[i] not in cache:cache[T[i]]=lift(T[i],fib)
                    V[k]&=cache[T[i]]
                V=A.close(V,rr)
            if V is None:
                del kids[j]
                alive&=~(1<<j)
                changed=True
            elif V!=W:
                kids[j]=(A,rr,st,fib,V)
                changed=True
        if not changed:return T,alive,t

def obs(A,R,T,alive):
    h=code(A.g,range(4))
    cells=[[r for C,r in R if C==v] for v in vac]
    if any(canon(h,code(A.g,vs)) in bad for vs in product(*cells)):return None
    if T is None:return None
    need={}
    for c,r in R:
        i=A.ix[c]
        if not T[i]>>r&1:return None
        need[i]=need.get(i,0)|1<<r
    L=set()
    for b,S in A.static().items():
        b&=alive
        L.add((b.bit_count(),0,S,b))
    def put(j,b):
        if not b&need.get(j,0):L.add((b.bit_count(),1,A.C[j],b))
    for c,r in R:
        for j in A.mv[A.ix[c]]:put(j,T[j]&A.nb[r])
    for j,b in enumerate(T):put(j,b)
    return sorted(L)

# A proof tree is a preorder sequence. 0 is an immediately justified leaf;
# an internal token 1+j chooses the jth sorted obligation. Every possible
# reply, in increasing abstract vertex index, must have a checked subtree.
def certify(k,use,depth):
    G=seed(*k)
    M=bag(G)
    T,alive,rounds=sieve(M) if use else (M.T,M.F,0)
    def visit(g,R,d,it=None):
        A=bag(g)
        L=obs(A,R,*( (T,alive) if g==G else (A.T,A.F) ))
        if L is None or L and not L[0][0]:
            if it is not None:assert next(it)==0
            return [0]
        if it is not None:
            v=next(it)
            assert v>0
            inds=[v-1]
        else:
            if not d:return None
            inds=list(range(min(len(L),10 if g==G and R==R0 else 2)))
            for t in (0,1):
                j=next((j for j,x in enumerate(L) if x[1]==t),None)
                if j is not None and j not in inds:inds.append(j)
        for j in inds:
            w,kind,S,b=L[j]
            if it is None and w>12:continue
            tree=[j+1]
            for v in bits(b):
                H=g if v<A.n else add(g,A.m[v-A.n])
                rr=R|{(S,min(v,A.n))} if kind else R
                sub=visit(H,rr,d-1,it)
                if sub is None:break
                tree+=sub
            else:return tree
        return None
    tree=visit(G,R0,depth)
    assert tree is not None,(k,use,depth)
    it=iter(tree)
    assert visit(G,R0,depth,it)==tree and next(it,None) is None
    return rounds,tree

# This schedule specifies only SEARCH hints; no exclusion is loaded as input.
jobs=[
 (15,55,0,1),(15,63,1,0),
 (7,63,0,1),(7,31,1,0),
 (63,7,0,3),(63,15,0,1),(63,31,0,2),(63,63,1,3),
 (7,25,0,4),(7,27,0,1),(7,57,0,1),(7,59,0,1),
 (30,31,0,3),(30,39,0,2),(30,47,0,2),(30,63,0,3),
 (31,7,0,3),(31,31,0,2),(31,39,0,1),(31,47,0,2),(31,63,0,3),
 (30,7,1,0)]
bad=set()
banned=set()
gone=[]
counts=Counter()
proof=[]
for a,b,s,d in jobs:
    r,t=certify((a,b),s,d)
    bad.add((a,b))
    proof.append((a,b,r,t))
    counts["tree leaves"]+=t.count(0)
    counts["tree internal nodes"]+=len(t)-t.count(0)
    print("checked",a,b,"lift sweeps",r,"preorder",",".join(map(str,t)),flush=True)
    for h in sorted(shapes-set(gone)):
        i=next((i for i in range(4) if flags[h,i]<=bad),None)
        if i is not None:
            gone.append(h)
            banned.update(images(h))
            print("excluded Q",h,"via vacancy",i,"private masks",
                  sorted(b for _,b in flags[h,i]),flush=True)
assert set(gone)==shapes
print("checked all five; leaves/internal",dict(counts),"proof SHA256",
      hashlib.sha256(repr(proof).encode("ascii")).hexdigest())
```
