```python
from collections import Counter
from functools import reduce, lru_cache
from hashlib import sha256
from math import gcd
import networkx as nx

E = [(4*j+i, 4*j+(i+1)%4) for j in range(2) for i in range(4)]
E += [(i,i+4) for i in range(4)] + [(0,2),(5,7)]
adj = [[] for _ in range(8)]
for j,(u,v) in enumerate(E):
    adj[u].append((v,j))
    adj[v].append((u,j))
def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m-=t
cycles=set()
def dfs(s,u,seen,m):
    for v,j in adj[u]:
        if v==s and seen.bit_count()>=3:
            cycles.add(m|1<<j)
        elif v>s and not (seen>>v)&1:
            dfs(s,v,seen|1<<v,m|1<<j)
for s in range(8): dfs(s,s,1<<s,0)
cycles=sorted(cycles,key=lambda c:(c.bit_count(),c))
cuts=[sum(1<<j for j,(u,v) in enumerate(E) if (s>>u ^ s>>v)&1) for s in range(128)]
G=nx.Graph(E)
idx={frozenset(e):j for j,e in enumerate(E)}
autos=[[idx[frozenset((f[u],f[v]))] for u,v in E]
       for f in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
seen=set()
sigs=[]
for p in range(1<<14):
    if p not in seen:
        orbit={sum(1<<perm[j] for j in bits(p))^c for perm in autos for c in cuts}
        assert seen.isdisjoint(orbit)
        seen.update(orbit)
        sigs.append(p)
assert len(seen)==16384 and len(sigs)==27

def unit(d,j): return tuple(int(i==j) for i in range(d))
def clip(R,A,f,nf,d):
    neg=[i for i,t in enumerate(f) if t<0]
    pos=[i for i,t in enumerate(f) if t>0]
    keep=[i for i,t in enumerate(f) if t>=0]
    col=1<<nf
    B=[R[i] for i in keep]
    D=[A[i]|(col if not f[i] else 0) for i in keep]
    if neg and pos:
        rows=[bytearray((len(R)+7)//8) for _ in range(nf)]
        for i,a in enumerate(A):
            k,z=i//8,1<<(i%8)
            for t in bits(a): rows[t][k]|=z
        rows=[int.from_bytes(row,'little') for row in rows]
        order=sorted(range(nf),key=lambda j:rows[j].bit_count())
        full=(1<<len(R))-1
        for i in neg:
            active=[t for t in order if A[i]>>t&1]
            for j in pos:
                common=A[i]&A[j]
                if common.bit_count()<d-2: continue
                face=full
                for t in active:
                    if common>>t&1:
                        face &= rows[t]
                        if face.bit_count()==2: break
                if face.bit_count()!=2: continue
                w=tuple(f[j]*x-f[i]*y for x,y in zip(R[i],R[j]))
                g=reduce(gcd,w)
                B.append(tuple(x//g for x in w))
                D.append(common|col)
    assert len(set(B))==len(B)
    return B,D

def generators(p):
    odd=[tuple(bits(c)) for c in cycles if (c&p).bit_count()%2]
    # Independent H-to-V verification of the signed cover cone from the
    # nonnegative orthant alone; no integrality theorem is needed here.
    R=[unit(15,i) for i in range(15)]
    A=[((1<<15)-1) ^ (1<<i) for i in range(15)]
    for t,js in enumerate(odd):
        f=[sum(v[j+1] for j in js)-v[0] for v in R]
        R,A=clip(R,A,f,15+t,15)
    mins=[]
    for m in sorted((p^c for c in cuts),key=int.bit_count):
        if not any(j&m==j for j in mins): mins.append(m)
    expected={(1,)+tuple(m>>j&1 for j in range(14)) for m in mins}
    expected.update((0,)+unit(14,j) for j in range(14))
    assert set(R)==expected
    # Lift each base ray to the two endpoints of 0 <= h <= N/7.
    T=[(0,)+v for v in R]
    T.extend((1,)+tuple(7*x for x in v) for v in R if v[0]==1)
    A=[]
    for h,n,*l in T:
        f=[h,n-7*h,*l,*[sum(l[j] for j in js)-n for js in odd]]
        assert min(f)>=0
        A.append(sum(1<<j for j,x in enumerate(f) if not x))
    nf=16+len(odd)
    rem=set(range(14))
    while rem:
        def score(t):
            f=[v[2+t]-v[0] for v in T]
            return sum(x<0 for x in f)*sum(x>0 for x in f),t
        j=min(rem,key=score)
        rem.remove(j)
        T,A=clip(T,A,[v[2+j]-v[0] for v in T],nf,16)
        nf+=1
    assert {v[1:] for v in T if not v[0]}==expected
    return sorted(T)

def rot(x,d,n):
    d%=n
    return ((x<<d)&((1<<n)-1))|(x>>(n-d))
@lru_cache(maxsize=160000)
def expand(m,r,shift,n):
    if r>=n//2: return (1<<n)-1
    x=rot(m,shift-r,n)
    width=1
    steps=2*r
    while steps:
        t=min(width,steps)
        x|=rot(x,t,n)
        width+=t
        steps-=t
    return x

def verify_palette(p,v):
    h,N,*L=v
    Q=N-2*h
    if Q==0:
        assert h==0 and min(L)==0 and sum(L)==1
        return
    n=2*Q
    def search(D,queue):
        while queue:
            u=queue.pop()
            for w,j in adj[u]:
                m=D[w]&expand(D[u],L[j],Q*(p>>j&1),n)
                if not m: return None
                if m!=D[w]:
                    D[w]=m
                    queue.append(w)
        todo=[i for i,m in enumerate(D) if m&(m-1)]
        if not todo: return [m.bit_length()-1 for m in D]
        u=min(todo,key=lambda i:(D[i].bit_count(),-len(adj[i]),i))
        for t in bits(D[u]):
            child=D.copy()
            child[u]=1<<t
            ans=search(child,[u])
            if ans is not None: return ans
        return None
    phases=search([1]+[(1<<n)-1]*7,[0])
    assert phases is not None
    # Explicit terminal memberships, not just phase-distance checks.
    # Each slot has mass 1/2. Test the endpoint sets under all four local
    # switches, which covers every edge in each of the 128 global switches.
    arcs=[[rot((1<<(Q-h))-1,a+t*Q,n) for t in range(2)] for a in phases]
    assert all(m.bit_count()==Q-h for pair in arcs for m in pair)
    for j,(u,w) in enumerate(E):
        for a in (0,1):
            for b in (0,1):
                diff=(arcs[u][a]^arcs[w][b]).bit_count()
                odd=(p>>j&1)^a^b
                cost=n-diff if odd else diff
                assert cost<=2*L[j], (p,v,j,a,b,cost)
    # Slot memberships aggregate to exactly the 256 terminal-subset variables.
    mass=Counter(sum(((arcs[i][0]>>s)&1)<<i for i in range(8)) for s in range(n))
    assert sum(mass.values())==2*Q
    assert all(sum(x for m,x in mass.items() if m>>i&1)==Q-h for i in range(8))

hist=Counter()
fingerprint=sha256()
for p in sigs:
    T=generators(p)
    for v in T:
        verify_palette(p,v)
        h,N=v[:2]
        hist[("vertex",h,N) if h else ("ray",N)]+=1
        fingerprint.update((":".join(map(str,(p,*v)))+"\n").encode("ascii"))
print("verified:",len(cycles),"simple cycles;",len(autos),"automorphisms;",
      len(sigs),"signatures;",len(seen),"labeled parity patterns")
print("counts (primitive homogeneous coordinates):",sorted(hist.items()))
print("SHA256, lines p:h:N:L0:...:L13 in lexicographic order:",fingerprint.hexdigest())
```
