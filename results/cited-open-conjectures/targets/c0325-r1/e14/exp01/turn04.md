```python
from itertools import combinations
from functools import reduce, lru_cache
from collections import Counter
import sympy as sp
from sympy.polys.rings import ring
import time, zlib, base64
src=r'''
from itertools import combinations
from functools import reduce,lru_cache
from collections import Counter
from sympy.polys.rings import ring
import sympy as sp
A,t=ring("t",sp.ZZ)
o,z=A.one,A.zero
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def norm(P):
    n=[x for x in P if x]
    if not n:return (z,z,z)
    g=reduce(lambda a,b:a.gcd(b),n)
    if n[0].LC<0:g=-g
    return tuple(x.exquo(g) for x in P)
@lru_cache(None)
def fac(f):
    if f.is_ground:return ()
    return tuple(h for h,k in f.factor_list()[1])
def factors(f):return fac(f.primitive()[1]) if f and not f.is_ground else ()
def labels(s):return tuple(map(int,s))
def setup(s,T,O):
    U=range(8); G=[]; j=0
    for n in labels(s):
        G.append(tuple(range(j,j+n))+(8,)); j+=n
    L=G+[labels(v) for v in T.split(",") if v]
    L+= [a for a in combinations(U,2) if not any(set(a)<=set(b) for b in L)]
    O=labels(O); P=dict(zip(O,[(o,z,z),(z,o,z),(z,z,o),(o,o,o)]))
    for i in O[4:]:
        F=[]
        for l in L:
            v=[a for a in P if a in l]
            if i in l and len(v)>=2:
                a,b=(P[k] for k in v[:2]); F.append((norm(cross(a,b)),a,b))
        if len(F)>1: B=norm(cross(F[0][0],F[1][0]))
        else:
            assert len(F)==1
            B=norm(tuple(a+t*b for a,b in zip(*F[0][1:])))
        P[i]=B
    N=set()
    for I in combinations(range(9),3):
        a,b,c=(P[k] for k in I)
        d=dot(cross(a,b),c)
        assert bool(d)!=any(set(I)<=set(l) for l in L)
        N.update(factors(d))
    S=[(l,norm(cross(P[l[0]],P[l[1]]))) for l in L if 8 not in l]
    return P,N,S
def anchor(P,N,S,i,j):
    q=norm(cross(S[i][1],S[j][1]))
    notq=set(N)
    def forbid(d,n):
        if not d:return False
        n.update(factors(d))
        return True
    if not all(forbid(dot(q,L),notq) for k,(l,L) in enumerate(S) if k not in (i,j)):return None
    pr=[norm(cross(P[8],P[k])) for k in range(8)]
    if not all(forbid(dot(q,L),notq) for L in pr):return None
    slots=sorted(set(range(9))-set(S[i][0]+S[j][0]))
    Q={k:norm(cross(q,P[k])) for k in slots}
    ss=[k for k in range(12) if k not in (i,j)]
    dom=[]; C=[]; bad=[]; tag=[]; supp=[]
    for k in ss:
        choices=[]
        for h in slots:
            if h in S[k][0]:continue
            b=norm(cross(S[k][1],Q[h])); n=set()
            if not all(forbid(dot(b,L),n) for m,(l,L) in enumerate(S) if k!=m):continue
            if not all(forbid(dot(b,L),n) for L in pr):continue
            choices.append(len(C)); C.append(b); bad.append(n); tag.append(h); supp.append(set(S[k][0]))
        if not choices:return None
        dom.append(choices)
    edge={}; roots=set()
    for X,Y in combinations(dom,2):
        for a in X:
            for b in Y:
                if tag[a]==tag[b]:
                    edge[a,b]=((tag[a],None),)
                    continue
                L=cross(C[a],C[b]); lab=[]
                for h in set(range(9))-supp[a]-supp[b]-{tag[a],tag[b]}:
                    d=dot(P[h],L)
                    if not d:lab.append((h,None))
                    else:
                        for f in factors(d):
                            if f not in notq:
                                lab.append((h,f)); roots.add(f)
                edge[a,b]=tuple(lab)
    def solve(f):
        D=[[a for a in X if f not in bad[a]] for X in dom]
        pairs={key:sum(1<<h for h in {h for h,g in L if g is None or g==f})
               for key,L in edge.items()}
        adj=[set() for _ in C]
        for (a,b),m in pairs.items():
            if m:adj[a].add(b);adj[b].add(a)
        def search(rem,chosen,covered):
            if not rem:return chosen if covered&255==255 else None
            if any(not X for X in rem):return None
            ix=min(range(len(rem)),key=lambda i:len(rem[i]))
            X,*R=[rem[ix]]+rem[:ix]+rem[ix+1:]
            for a in X:
                cov=covered|(1<<tag[a])
                for b in chosen:cov|=pairs[min(a,b),max(a,b)]
                ans=search([[b for b in Y if b in adj[a]] for Y in R],chosen+[a],cov)
                if ans:return ans
        return search(D,[],0)
    hits=[]
    for f in [None]+sorted(roots,key=str):
        ans=solve(f)
        if ans:hits.append((str(f),[(ss[k],tag[next(a for a in X if a in ans)]) for k,X in enumerate(dom)]))
    return len(roots),hits
data="""3 422 046,256,147,057 014537862
4 422 046,256,147,357 014526873
7 3311 036,146,256,137,047 013426578
8 3311 036,146,137,047,267 013456728
9 3311 036,246,156,137,047 013426578
10 3311 036,156,137,047,267 013427658
11 32111 035,145,136,046,256,237 013456278
12 32111 035,145,136,046,237,567 013425678
13 32111 035,245,136,046,237,147 013425678
14 32111 035,136,046,256,237,147 013426578
15 32111 035,136,046,237,147,567 013426758
16 32111 035,136,046,256,237,157 013426578
17 32111 035,245,136,046,157,267 013425678
18 32111 035,136,046,256,247,157 013426578
19 32111 035,136,046,256,237,457 013426578
20 32111 035,046,156,137,457,267 013456728
22 32111 035,136,456,237,157,067 013456728
23 32111 035,136,256,247,157,067 013756248
24 32111 035,136,456,247,157,067 013456728
27 2222 024,135,036,146,127,057 012346857
29 221111 024,125,035,136,456,147,067 012345678
30 221111 024,125,035,136,456,347,067 012345678
31 221111 024,035,145,126,137,257,067 012345768
32 221111 024,035,126,456,137,257,067 012357648
34 221111 024,035,145,126,347,257,067 012345768
35 221111 024,035,126,456,147,257,067 012746538
36 221111 024,035,126,456,347,157,067 012546738
37 221111 024,035,146,256,347,157,067 012546738"""
'''
exec(src)
start=time.monotonic()
for line in data.splitlines():
    k,s,T,O=line.split()
    P,N,S=setup(s,T,O)
    counts=[0,0,0,0]
    for i,j in combinations(range(12),2):
        if set(S[i][0])&set(S[j][0]):continue
        counts[0]+=1
        res=anchor(P,N,S,i,j)
        if res is None:continue
        n,hits=res
        counts[1]+=1;counts[2]+=n;counts[3]+=len(hits)
        if hits: print("CANDIDATE",k,i,j,hits,flush=True)
    print(k,"disjoint, admissible, exceptional-factor tests, hits",counts,"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>255:break
```
