```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np
import base64,zlib

seeds = [
    (682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118),
    (590,1173,2339,1137,2218,796,2441,850,1252,3233,2826,1620)]
ledger = [
 (0,85,[85,4181]),(0,118,[85,106,420,1554,6792,7425]),
 (0,660,[85,420,1554,2696,4202,7425]),(0,683,[106,420,1554,2696,4181,7425]),
 (1,512,[1620,2826,3233,3668,3745,3850,5716,6922,7329,7764,7841,7946]),
 (1,590,[1620,2826,3668,3850,7329,7841]),(1,591,[1620,2826,3668,3850,7329,7841]),
 (1,596,[1620,3668,5716,6922,7329,7764,7841,7946]),
 (1,1536,[1620,2826,3233,3668,3745,3850,5716,6922,7329,7764,7841,7946]),
 (1,1620,[1620,3668,5716,6922,7329,7764,7841,7946]),
 (1,1697,[3233,3745,5716,6922,7329,7764,7841,7946]),
 (1,3584,[1620,2826,3233,3668,3745,3850,5716,6922,7329,7764,7841,7946]),
 (1,3668,[1620,3668,5716,6922,7329,7764,7841,7946])]

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def edge(A,i,j):
    A[i]|=1<<j
    A[j]|=1<<i

def comp(A,s):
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

def p6(A,full_count=False):
    h=[0]*6
    def dfs(i,d,av):
        h[d]+=1
        if d==5:
            return True
        new=av&~A[i]
        for j in bits(av&A[i]):
            if dfs(j,d+1,new) and not full_count:
                return True
        return False
    for i in range(len(A)):
        if dfs(i,0,((1<<len(A))-1)^(1<<i)) and not full_count:
            return True
    return (h[0],*(x//2 for x in h[1:])) if full_count else False

def attach(R,M,q=0):
    r=len(R)
    A=list(R)+[0]*(len(M)+q+1)
    for i,m in enumerate(M,r+1):
        edge(A,i,r)
        for j in bits(m):
            edge(A,i,j)
    return A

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

    def station(self,K):
        L=[]
        for s in K:
            a=0
            for c in comp(self.U,s):
                if c not in self.cache:
                    self.cache[c]=bool(self.trap(c,2).any())
                if self.cache[c]:
                    a|=c
            L.append(a)
        return L

    def guards(self):
        K=self.station([self.full^a for a in self.f])
        history=[tuple(K)]
        while any(K):
            P=list(map(int,self.expand(np.array(K,dtype=np.uint32))))
            S=K.copy()
            for v,ne in enumerate(self.nb):
                for w in ne:
                    S[v]&=P[w]
            L=self.station(S)
            if L==K:
                break
            history.extend((tuple(S),tuple(L)))
            K=L
        return history

def pairtable(R,types):
    tab={}
    r=len(R)
    for a,b in combinations_with_replacement(types,2):
        flags=0
        for e in (0,1):
            A=attach(R,[a,b])
            if e:
                edge(A,r+1,r+2)
            if not p6(A) and Game(A).trap((1<<r)-1,2).any():
                flags|=1<<e
        tab[a,b]=tab[b,a]=flags
    return tab

def profiles(R,types,tab,d):
    init=[a.bit_count() for a in R]
    if max(init)>d:
        return
    types=[m for m in types if m.bit_count()+1<=d]
    def walk(M,off,dr,dx):
        if len(M)==d:
            if any(M):
                yield M
            return
        for k in range(off,len(types)):
            m=types[k]
            if any(dr[j]>=d for j in bits(m)):
                continue
            flags=[tab[m,a] for a in M]
            if not all(flags):
                continue
            ndx=[a+(b==2) for a,b in zip(dx,flags)]+[1+m.bit_count()+flags.count(2)]
            if max(ndx)>d:
                continue
            ndr=dr.copy()
            for j in bits(m):
                ndr[j]+=1
            yield from walk(M+(m,),k,ndr,ndx)
    yield from walk((),0,init,[])

def bounds(R,M,tab,q):
    d,r=len(M),len(R)
    F=attach(R,M,q)
    U=F.copy()
    for i,j in combinations(range(d+q),2):
        flags=tab[M[i],M[j]] if j<d else 3
        if flags==2:
            edge(F,r+1+i,r+1+j)
        if flags&2:
            edge(U,r+1+i,r+1+j)
    for i,a in enumerate(F):
        if a.bit_count()==d:
            for j in list(bits(U[i]&~a)):
                U[j]&=~(1<<i)
            U[i]=a
    return F,U

def forced_path(F,U):
    # Consecutive pairs must be forced edges, all chords forced nonedges.
    def dfs(i,d,av):
        nxt=av&F[i]
        if d==5:
            return bool(nxt)
        av&=~U[i]
        return any(dfs(j,d+1,av) for j in bits(nxt))
    return any(dfs(i,1,((1<<len(F))-1)^(1<<i)) for i in range(len(F)))

openroots=[]
switchroots=[]
combined=Counter()
for ci,ex,v in ledger:
    R=list(seeds[ci])+[0]
    for j in bits(ex):
        edge(R,12,j)
    types=[0]+v
    tab=pairtable(R,types)
    stats=Counter()
    for d in range(5,10):
        for M in profiles(R,types,tab,d):
            for n in (22,23):
                q=n-14-d
                if q<0:
                    continue
                F,U=bounds(R,M,tab,q)
                if len(list(comp(U,(1<<n)-1)))!=1:
                    kind="no connected completion"
                else:
                    g=Game(F,U)
                    H=g.guards()
                    kind="stationary" if not all(H[0]) else "switch-only" if not all(H[-1]) else "open"
                    if kind=="switch-only":
                        switchroots.append((ci,ex,n,d,M,F,U,H))
                    if kind=="open" and forced_path(F,U):
                        kind="forced P6"
                    if kind=="open":
                        openroots.append((ci,ex,n,d,M,F,U))
                stats[n,d,kind]+=1
                combined[n,d,kind]+=1
    print("13-core",ci,ex,"profile classifications",sorted(stats.items()),flush=True)
print("merged",sorted(combined.items()),"open intervals",len(openroots),"strict",len(switchroots),flush=True)

# Branch only unresolved intervals. Output a work ledger if a loose root
# needs more branching than this turn's allowance.
for ci,ex,n,d,M,F,U in openroots:
    q=n-14-d
    print("root",ci,ex,n,d,M,"optional edges",sum((a^b).bit_count() for a,b in zip(F,U))//2,flush=True)
if switchroots:
    ci,ex,n,d,M,F,U,H=switchroots[0]
    print("strict root",ci,ex,n,d,M,"F",F,"U",U,"K",H,flush=True)

out=Counter()
examples={}
def split(F,U,d):
    n=len(F)
    full=(1<<n)-1
    if max(a.bit_count() for a in F)>d:
        out["degree"]+=1
        return
    U=U.copy()
    for i,a in enumerate(F):
        if a.bit_count()==d:
            for j in list(bits(U[i]&~a)):
                U[j]&=~(1<<i)
            U[i]=a
    if len(list(comp(U,full)))!=1:
        out["disconnected"]+=1
        return
    if forced_path(F,U):
        out["forced P6"]+=1
        return
    g=Game(F,U)
    H=g.guards()
    if not all(H[-1]):
        k="switch-only" if all(H[0]) else "stationary"
        out[k]+=1
        if k not in examples:
            examples[k]=F,U,[(sum(s.bit_count() for s in t),sum(map(bool,t))) for t in H]
        return
    T=g.trap(full,3)
    if not T.any():
        out["unrestricted exclusion"]+=1
        return
    candidates=[(i,j) for i in range(n) for j in bits(U[i]&~F[i]) if j>i]
    if not candidates:
        masks=[int(T[p]) for p in combinations_with_replacement(range(n),3)]
        assert all(masks)
        out["exact survivor"]+=1
        print("candidate",F,p6(F,True),base64.b64encode(zlib.compress(np.array(masks,dtype='<u4').tobytes())).decode(),flush=True)
        return
    # Prefer connecting a currently isolated exterior vertex.
    i,j=min(candidates,key=lambda e:min(F[e[0]].bit_count(),F[e[1]].bit_count()))
    V=U.copy()
    V[i]&=~(1<<j)
    V[j]&=~(1<<i)
    split(F,V,d)
    B=F.copy()
    edge(B,i,j)
    split(B,U,d)

for ci,ex,n,d,M,F,U in openroots:
    optional=sum((a^b).bit_count() for a,b in zip(F,U))//2
    if optional<=12:
        split(F,U,d)
    else:
        out["large root deferred"]+=1
print("unresolved root refinements",out,"sample strict subbranch",examples.get("switch-only"),flush=True)
```
