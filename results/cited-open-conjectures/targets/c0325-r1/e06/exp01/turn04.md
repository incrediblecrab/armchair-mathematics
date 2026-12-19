```python
from itertools import combinations as C, product
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

t0=monotonic()
pc=int.bit_count
def bits(m):
    while m:
        v=m&-m
        yield v.bit_length()-1
        m-=v
def lines(n,L):
    taken={ij for m in L for ij in C(bits(m),2)}
    return tuple(L)+tuple(1<<i|1<<j for i,j in C(range(n),2) if (i,j) not in taken)
def ext(n,L):
    A=lines(n,L)
    def rec(j,m,T):
        yield tuple(sorted([x for x in L if x not in T]+[x|1<<n for x in T]))
        for z in range(j,len(A)):
            if not m&A[z]: yield from rec(z+1,m|A[z],T+(A[z],))
    yield from rec(0,0,())
def sig(n,L,mark):
    I=[[] for _ in range(n)]; M=[[0]*n for _ in range(n)]
    for m in L:
        T=tuple(bits(m))
        for i in T:
            I[i].append(T)
            for j in T:
                if i!=j: M[i][j]=m
    col=tuple(int(mark and j==n-1) for j in range(n))
    while True:
        s=tuple((col[i],tuple(sorted(tuple(sorted(col[j] for j in T)) for T in I[i]))) for i in range(n))
        D={a:k for k,a in enumerate(sorted(set(s)))}
        c=tuple(D[x] for x in s)
        if len(set(col))==len(D): return tuple(sorted(s)),(c,M)
        col=c
def iso(A,B):
    c,P=A; d,Q=B; n=len(c)
    J=[[j for j in range(n) if c[i]==d[j]] for i in range(n)]
    O=sorted(range(n),key=lambda i:(len(J[i]),-sum(map(bool,P[i])))); f=[0]*n
    def rec(k,m):
        if k==n:return True
        i=O[k]
        for j in J[i]:
            if m>>j&1:continue
            for z,h in enumerate(O[:k]):
                a=P[i][h]; b=Q[j][f[h]]
                if pc(a)!=pc(b) or (a and any(((a>>q)^(b>>f[q]))&1 for q in O[:z])):break
            else:
                f[i]=j
                if rec(k+1,m|1<<j):return True
        return False
    return rec(0,0)
def unique(n,src,marked=False):
    G=defaultdict(list)
    for L in src:
        k,A=sig(n,L,marked)
        if not any(iso(A,B) for B in G[k]):
            G[k].append(A); yield L
def sk(n,L):
    q=1<<n
    P=[m^q for m in L if m&q]
    P.extend(1<<i for i in bits((q-1)^sum(P)))
    F=[m for m in lines(n,[m for m in L if not m&q]) if not any(m&g==m for g in P)]
    return tuple(sorted(P)),tuple(sorted(F))
def admiss(n,s):
    return len(s[1])>=17-n and all(sum(m>>i&1 for m in s[1])<=15-n for i in range(n))
S={}; G={}; base=[()]
def profile(s):return tuple(tuple(sorted(Counter(map(pc,a)).items())) for a in s)
for n in range(2,9):
    base=list(unique(n+1,(E for L in base for E in ext(n,L))))
    k=n+1
    if k in (8,9):
        S[k]=[sk(k,E) for L in base for E in unique(k+1,(T for T in ext(k,L) if admiss(k,sk(k,T))),True)]
        G[k]=defaultdict(list)
        for i,s in enumerate(S[k]):G[k][profile(s)].append(i)
def cn(n,k):return comb(n,k) if 0<=k<=n else 0
def g(m):return 3-m if m>=2 else 0
tests=[(u,v,h) for h in (0,1) for u in range(2-h,9) for v in range(2-h,10)]
@lru_cache(None)
def line(a,b,hp):
    return np.array([sum(g(i+j+h*hp)*cn(a,i)*cn(8-a,u-i)*cn(b,j)*cn(9-b,v-j)
              for i in range(a+1) for j in range(b+1)) for u,v,h in tests],dtype=np.int32)
o=line(1,1,0)
def contrib(n,pr):
    return sum(c*(line(k,0,1) if n==8 else line(0,k,1)) for k,c in pr[0])+sum(
        c*((line(k,1,0) if n==8 else line(1,k,0))-k*o) for k,c in pr[1])
P={n:list(G[n]) for n in S}; V={n:np.stack([contrib(n,p) for p in P[n]]) for n in S}
off=72*o-np.array([3*cn(8,u)*cn(9,v) for u,v,h in tests])
def scalar_score(n,s):
    a,f=s; L=[m|1<<n for m in a]+list(f)
    X=np.arange(1<<(n+1),dtype=np.int32)
    bc=np.array([pc(int(j)) for j in X],dtype=np.int16)
    counts=[bc[X&m] for m in L]
    score=sum(np.where(k>=2,3-k,0) for k in counts)
    rank=bc>=3
    for m in L:rank&=(X&~m)!=0
    return np.all(score[rank]>=3)
@lru_cache(None)
def mono(n,i):return scalar_score(n,S[n][i])
pairs=[(i,j) for a,row in enumerate(V[8]) for b in np.flatnonzero(np.all(V[9]+row+off>=0,axis=1))
       for i in G[8][P[8][a]] if mono(8,i) for j in G[9][P[9][b]] if mono(9,j)]
print("starting pairs",len(pairs),flush=True)

# For each candidate pattern of secants owned by a point x, compute its exact
# maximum Melchior excess loss on EVERY restriction {x}+opposite subset (+/-p).
# These are single-point extensions; membership of each line is completely known.
@lru_cache(None)
def patterns(n,idx,cap):
    par,fin=S[n][idx]
    X=np.arange(1<<n)
    bc=np.array([pc(k) for k in range(1<<n)],dtype=np.int16)
    t=[bc[X&m] for m in fin]
    raw=sum(np.where(k>=2,3-k,0) for k in t)+bc
    lim=[]
    for h in (0,1):
        a=raw.copy()+h
        for m in par:
            k=bc[X&m]+h
            a+=np.where(k>=2,3-k,0)
        lim.append(a-3)
    # With p present every nonempty opposite subset has rank three.
    # Without p, rank <3 iff the opposite subset is collinear with x.
    valid1=(bc>0)
    out=[]
    def visit(j,used,Z,T):
        if T:
            rk=bc>=2
            for z in T:rk &= (X&~fin[z])!=0
            if np.any(Z[valid1]>lim[1][valid1]) or np.any(Z[rk]>lim[0][rk]):
                # Other secants could lower the rank of a particular p-free
                # restriction, so do not prune descendants on this criterion.
                pass
            else:out.append((sum(1<<z for z in T),used))
        for z in range(j,len(fin)):
            m=fin[z]
            if not (m&used) and pc(m|used)<=cap:
                k=t[z]
                visit(z+1,used|m,Z+np.where(k>=2,k+1,0),T+(z,))
    visit(0,0,np.zeros(len(X),dtype=np.int16),())
    return tuple(out)
def deg(F,n):return [sum(m>>i&1 for m in F) for i in range(n)]
def domains(i,j):
    ans=[]
    for n,s,k in ((8,i,j),(9,j,i)):
        b=17-n
        dom=[patterns(b,k,b-d) for d in deg(S[n][s][1],n)]
        if any(not t for t in dom):return
        for z in range(len(S[b][k][1])):
            if not any(any(a>>z&1 for a,m in D) for D in dom):return
        if sum(max(pc(m) for a,m in D) for D in dom)<sum(map(pc,S[b][k][1])):return
        ans.append(dom)
    return ans

# An owner pattern uses each mixed pair in it once. Exact-cover columns:
# each owner picks one pattern, each finite line has one owner, and each
# mixed pair may be occupied by at most one of the two kinds of pattern.
# Represent the latter by two reified occupancy bits rather than a quadratic
# number of pattern incompatibilities.
def cover(i,j,dom):
    v=IDPool(); clauses=[]
    def exactly(A):
        clauses.append(A)
        if len(A)>1:clauses.extend(CardEnc.atmost(A,1,vpool=v,encoding=EncType.seqcounter).clauses)
    for d,(n,idx) in enumerate(((8,j),(9,i))):
        b=17-n; fin=S[b][idx][1]
        cols=[[] for _ in fin]
        for x,D in enumerate(dom[d]):
            row=[]
            for pat,m in D:
                u=v.id(); row.append(u)
                for z in bits(pat):cols[z].append(u)
                for y in bits(m):
                    cell=v.id(("c",x,y) if d==0 else ("c",y,x))
                    clauses.append([-u,cell if d==0 else -cell])
            exactly(row)
        for A in cols:exactly(A)
    with Solver(name='cadical195',bootstrap_with=clauses) as so:
        so.conf_budget(3000)
        return so.solve_limited()
ok=[]; unknown=[]; count=0; processed=0
for i,j in pairs:
    D=domains(i,j)
    if D:
        count+=1
        q=cover(i,j,D)
        if q is True:ok.append((i,j))
        if q is None:unknown.append((i,j))
    processed+=1
    if processed%600==0:print("progress",processed,count,len(ok),len(unknown),round(monotonic()-t0,1),flush=True)
    if monotonic()-t0>264:break
print("processed/domain/SAT/unknown",processed,count,len(ok),len(unknown),"seconds",round(monotonic()-t0,1))
print("SAT grid-size distribution",sorted(Counter((max(map(pc,S[8][i][0])),max(map(pc,S[9][j][0]))) for i,j in ok).items()))
def compact(n,i):
    a,b=S[n][i]
    return [tuple(x for x in a if pc(x)>1),tuple(x for x in b if pc(x)>2)]
# Preserve the new catalog compactly by its deterministic indices, not filenames.
import struct,base64,zlib
for label,vals in [('SAT',ok),('unknown',unknown)]:
    data=b''.join(struct.pack('<HH',i,j) for i,j in vals)
    print(label,'portable indices',base64.b64encode(zlib.compress(data,9)).decode())
print("explicit input sample",[(i,j,compact(8,i),compact(9,j)) for i,j in ok[:5]])
```
