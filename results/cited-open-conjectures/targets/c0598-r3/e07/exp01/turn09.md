```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import base64, json, zlib
import networkx as nx
import numpy as np

seeds = [
    (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118),
    (590,1173,2339,1137,2218,796,2441,850,1252,3233,2826,1620)]
parents = [(0,m) for m in (85,118,660,683)]+[(1,m) for m in (512,590,591,596,1536,1620,1697,3584,3668)]

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def edge(A,i,j):
    A[i]|=1<<j
    A[j]|=1<<i

def extend(A,m):
    B=list(A)+[m]
    for j in bits(m):
        B[j]|=1<<len(A)
    return tuple(B)

def components(A,s):
    while s:
        f=c=s&-s
        while f:
            u=0
            for i in bits(f):
                u|=A[i]
            f=u&s&~c
            c|=f
        yield c
        s^=c

def p6(A,count=False):
    h=[0]*6
    def dfs(i,d,av):
        h[d]+=1
        if d==5:
            return True
        new=av&~A[i]
        for j in bits(av&A[i]):
            if dfs(j,d+1,new) and not count:
                return True
        return False
    for i in range(len(A)):
        if dfs(i,0,((1<<len(A))-1)^(1<<i)) and not count:
            return True
    return (h[0],*(x//2 for x in h[1:])) if count else False

def graph(A):
    G=nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from((i,j) for i,a in enumerate(A) for j in bits(a) if j>i)
    return G

def attach(A,M,q=0):
    r=len(A)
    B=list(A)+[0]*(len(M)+q+1)
    for i,m in enumerate(M,r+1):
        edge(B,r,i)
        for j in bits(m):
            edge(B,i,j)
    return B

class Game:
    def __init__(self,F,U=None):
        U=F if U is None else U
        self.n=n=len(F)
        self.full=(1<<n)-1
        self.U=U
        self.f=[a|1<<i for i,a in enumerate(F)]
        self.nb=[list(bits(a)) for a in self.f]
        width=max(map(len,self.nb))
        self.ix=np.array([a+[a[0]]*(width-len(a)) for a in self.nb])
        self.tabs=[]
        for off in range(0,n,8):
            b=[0]*256
            for m in range(1,256):
                j=off+(m&-m).bit_length()-1
                b[m]=b[m&(m-1)]|((U[j]|1<<j) if j<n else 0)
            self.tabs.append(np.array(b,dtype=np.uint32))
        self.cache={}

    def expand(self,T):
        E=self.tabs[0][T&255]
        for i,b in enumerate(self.tabs[1:],1):
            E|=b[(T>>(8*i))&255]
        return E

    def trap(self,s,h):
        T=np.full((self.n,)*h,s,dtype=np.uint32)
        safe=np.array([self.full^a for a in self.f],dtype=np.uint32)
        for ax in range(h):
            shape=[1]*h
            shape[ax]=self.n
            T&=safe.reshape(shape)
        while T.any():
            E=self.expand(T)
            for ax in range(h):
                E=np.bitwise_and.reduce(np.take(E,self.ix,axis=ax),axis=ax+1)
            new=T&E
            if np.array_equal(new,T):
                break
            T=new
        return T

    def stationary(self,K):
        L=[]
        for s in K:
            a=0
            for c in components(self.U,s):
                if c not in self.cache:
                    self.cache[c]=bool(self.trap(c,2).any())
                if self.cache[c]:
                    a|=c
            L.append(a)
        return L

    def guards(self):
        K=self.stationary([self.full^a for a in self.f])
        history=[tuple(K)]
        while any(K):
            P=list(map(int,self.expand(np.array(K,dtype=np.uint32))))
            S=K.copy()
            for v,ne in enumerate(self.nb):
                for w in ne:
                    S[v]&=P[w]
            L=self.stationary(S)
            if L==K:
                break
            history.extend((tuple(S),tuple(L)))
            K=L
        return history

# Each bit index of a Python integer represents a possible connector mask.
# Cache forbidden local assignments on repeated four- and five-subsets.
from functools import lru_cache
class MaskSpace:
    def __init__(self,n):
        self.n=n
        self.all=(1<<(1<<n))-1
        self.one=[self.all//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
        self.small=[]
        for d in range(n+1):
            by=bytearray((1<<n)//8)
            for m in range(1,1<<n):
                if m.bit_count()<=d:
                    by[m>>3]|=1<<(m&7)
            self.small.append(int.from_bytes(by,"little"))

    @lru_cache(maxsize=24000)
    def clause(self,S,m):
        out=self.all
        for i in bits(S):
            out &= self.one[i] if m>>i&1 else ~self.one[i]
        return out

space={n:MaskSpace(n) for n in (13,14)}
for n,sp in space.items():
    assert all(((sp.one[i]>>k)&1)==((k>>i)&1) for i in range(n) for k in (0,37,43,(1<<n)-1))

def candidate_extensions(A,cap,leaf):
    n=len(A)
    sp=space[n]
    ok=sp.small[cap-1 if leaf else cap]
    for i,a in enumerate(A):
        if a.bit_count()>=cap:
            ok&=~sp.one[i]
    if leaf:
        for i in range(n):
            for j in bits(A[i]):
                for k in bits(A[j]&~A[i]&~(1<<i)):
                    for l in bits(A[k]&~(A[i]|A[j]|1<<i|1<<j)):
                        S=(1<<i)|(1<<j)|(1<<k)|(1<<l)
                        ok&=~sp.clause(S,1<<i)
        # Few small masks remain: do the independent complete DFS.
        for m in bits(ok):
            if not p6(attach(A,[m])):
                yield m
        return
    for sub in combinations(range(n),5):
        S=sum(1<<i for i in sub)
        cc=list(components(A,S))
        if len(cc)>2:
            continue
        ends=[]
        for c in cc:
            ds=[(i,(A[i]&c).bit_count()) for i in bits(c)]
            if len(ds)>1 and (max(d for i,d in ds)>2 or sum(d==1 for i,d in ds)!=2):
                break
            ends.append([i for i,d in ds if d<=1])
        else:
            for t in product(*ends):
                ok&=~sp.clause(S,sum(1<<i for i in t))
    yield from bits(ok)

classes={}
census=Counter()
for ci,m in parents:
    A=extend(seeds[ci],m)
    for t in candidate_extensions(A,8,False):
        census["rooted extension masks"]+=1
        B=extend(A,t)
        if max(a.bit_count() for a in B)>8:
            continue
        G=graph(B)
        sig=tuple(sorted((G.degree(i),nx.triangles(G,i),sum(G.degree(j) for j in G[i])) for i in G))
        bucket=classes.setdefault(sig,[])
        if any(nx.is_isomorphic(G,g) for g,*_ in bucket):
            continue
        hard=bool(Game(B).trap(16383,2).any())
        bucket.append((G,ci,m,t,B,hard))
        census["distinct"]+=1
        census["distinct hard"]+=int(hard)
print("14-extension census",census,flush=True)

ledger=[]
for bucket in classes.values():
    for _,ci,m,t,B,hard in bucket:
        if not hard:
            continue
        v=[s for s in candidate_extensions(B,8,True) if Game(attach(B,[s])).trap(16383,2).any()]
        if v:
            ledger.append((ci,m,t,v))
print("14-residuals with connector",len(ledger),"trace counts",Counter(len(v) for *_,v in ledger),
      "compressed JSON ledger (seed,first mask,second mask,viable masks)",
      base64.b64encode(zlib.compress(json.dumps(ledger,separators=(',',':')).encode(),9)).decode(),flush=True)

# Necessary edge x-y witnessed by the actual six vertices y-v-x-a-b-c.
# This bound can be applied before spending time on an exact two-trace game.
def mandatory(B,a,b):
    common_miss=((1<<len(B))-1)&~(a|b)
    for x in bits(a&~b):
        for y in bits(B[x]&common_miss):
            if B[y]&common_miss&~B[x]:
                return True
    return False

total=Counter()
roots=[]
for ci,m,t,v in ledger:
    B=extend(extend(seeds[ci],m),t)
    r=len(B)
    for d in range(max(a.bit_count() for a in B),9):
        types=[s for s in [0]+v if 1+s.bit_count()<=d and all(B[j].bit_count()<d for j in bits(s))]
        must={(a,b):mandatory(B,a,b) or mandatory(B,b,a) for a,b in product(types,repeat=2)}
        def rec(M,start,dr,dx):
            if len(M)==d:
                if any(M):
                    yield M
                return
            for k in range(start,len(types)):
                a=types[k]
                if any(dr[j]>=d for j in bits(a)):
                    continue
                add=[must[a,b] for b in M]
                newdx=[b+i for b,i in zip(dx,add)]+[1+a.bit_count()+sum(add)]
                if max(newdx)>d:
                    continue
                newdr=dr.copy()
                for j in bits(a):
                    newdr[j]+=1
                yield from rec(M+(a,),k,newdr,newdx)
        for M in rec((),0,[a.bit_count() for a in B],[]):
            q=23-r-1-d
            F=attach(B,M,q)
            U=F.copy()
            for i,j in combinations(range(d+q),2):
                edge(U,r+1+i,r+1+j)
                if j<d and must[M[i],M[j]]:
                    edge(F,r+1+i,r+1+j)
            for i,a in enumerate(F):
                if a.bit_count()==d:
                    for j in list(bits(U[i]&~a)):
                        U[j]&=~(1<<i)
                    U[i]=a
            if len(list(components(U,(1<<23)-1)))!=1:
                total[d,"disconnected"]+=1
                continue
            g=Game(F,U)
            H=g.guards()
            k="stationary" if not all(H[0]) else "switch-only" if not all(H[-1]) else "open"
            total[d,k]+=1
            if k!="stationary":
                roots.append((ci,m,t,d,M,k))
            if k=="open":
                masks=[int(gm) for gm in []]
                T=g.trap(g.full,3)
                total[d,"unrestricted relaxed placement-covering" if T.any() else "unrestricted relaxed empty"]+=1
                if F==U and T.any():
                    masks=[int(T[p]) for p in combinations_with_replacement(range(23),3)]
                    if all(masks):
                        print("complete candidate",F,p6(F,True),base64.b64encode(zlib.compress(np.array(masks,dtype='<u4').tobytes())).decode())
print("14-core order-23 degree-feasible profiles",sorted(total.items()),"nonstationary roots",roots[:60],"total",len(roots),flush=True)
```
