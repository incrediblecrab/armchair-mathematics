```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import comb
import numpy as np
import sympy as sp

# Reconcile the two b=9 censuses. The 21,755-orbit count excluded one
# packed profile by the stronger named-subset Melchior test. Count its
# diagrams too, so that the final orbit totals use the same cutoff for all b.
already = {
    "31111/5": "22221/54333 22221/55".split(),
    "511/3": "222111/4443333 222111/6333 222111/64 22221/5333333 22221/54333 22221/55 32211/4433333 32211/44433 32211/533333 32211/5433".split(),
    "52/": "222111/4443333 222111/6333 222111/64 321111/444333 321111/633".split()
}

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def bits(x):
    while x:
        u=x&-x
        yield u.bit_length()-1
        x-=u

def name(d,f):
    return ''.join(map(str,d))+'/'+''.join(str(k) for k in f if k>2)

def parts(n,k):
    if not n: yield ()
    for i in range(min(n,k),0,-1):
        for p in parts(n-i,i):yield (i,)+p

@lru_cache(None)
def finite(n,k):
    if k<=2:return ((2,)*n,) if k==2 or n==0 else ()
    w=C(k,2)
    return tuple((k,)*i+p for i in range(n//w+1) for p in finite(n-i*w,k-1))

def halves(n,m):
    for d in parts(n,min(n-1,m-2)):
        for f in finite(C(n,2)-sum(C(k,2) for k in d),min(len(d),n-1,m-1)):
            if len(f)<m or sum(f)>n*(m-2):continue
            ks=sorted((k for k in d+f if k>2),reverse=True)
            if all(sum(ks[:j])-C(j,2)<=n for j in range(2,len(ks)+1)):
                yield d,f

queries=[(r,s,h) for r in range(8) for s in range(10) for h in range(2) if r+s+h>=2]
rhs=np.array([3*C(7,r)*C(9,s) for r,s,h in queries])
@lru_cache(None)
def weight(i,j,e):
    return np.array([sum(C(i,u)*C(7-i,r-u)*C(j,v)*C(9-j,s-v)*
                         (3-k+(r+s+h)*(k==r+s+h))
                         for u in range(max(0,r-7+i),min(i,r)+1)
                         for v in range(max(0,s-9+j),min(j,s)+1)
                         if (k:=u+v+h*e)>=2) for r,s,h in queries])

@lru_cache(None)
def row(d,f,red):
    def w(k,l,e):return weight(k,l,e) if red else weight(l,k,e)
    return (sum(v*w(k,0,1) for k,v in Counter(d).items())+
            sum(v*(w(k,1,0)-k*weight(1,1,0)) for k,v in Counter(f).items()))

@lru_cache(None)
def action(d):
    n=sum(d); off=0; D=[]
    for k in d:
        D.append(((1<<k)-1)<<off);off+=k
    G=[]
    def visit(i,used,p):
        if i==len(d):
            g=[0]*(1<<n)
            for x in range(1,len(g)):
                t=x&-x;g[x]=g[x-t]|1<<p[t.bit_length()-1]
            G.append((p,g));return
        for j,k in enumerate(d):
            if k==d[i] and not used>>j&1:
                for q in permutations(bits(D[j])):visit(i+1,used|1<<j,p+q)
    visit(0,0,())
    return D,G

@lru_cache(None)
def skeletons(p,m):
    d,f=p;n=sum(d);D,G=action(d)
    states=[()]
    for k in (k for k in f if k>2):
        pool=[sum(1<<i for i in q) for q in combinations(range(n),k)]
        pool=[v for v in pool if all((v&w).bit_count()<=1 for w in D)]
        seen=set();after=[]
        for es in states:
            for v in pool:
                if any((u&v).bit_count()>1 for u in es):continue
                q=tuple(sorted(es+(v,)))
                if q not in seen:
                    after.append(q);seen.update(tuple(sorted(g[x] for x in q)) for _,g in G)
        states=after
    ret=[]
    for es in states:
        doubles=[1<<i|1<<j for i,j in combinations(range(n),2)
                 if not any((v>>i&1) and (v>>j&1) for v in (*es,*D))]
        E=tuple(sorted(es+tuple(doubles),key=lambda v:(-v.bit_count(),v)))
        cap=tuple(m-sum(v>>i&1 for v in E) for i in range(n))
        if min(cap)<2:continue
        H=[(l,tuple(E.index(g[v]) for v in E)) for l,g in G
           if tuple(sorted(g[x] for x in es))==es]
        ret.append((D,E,cap,H))
    return ret

@lru_cache(None)
def fits(f,cap):
    @lru_cache(None)
    def rec(i,bins):
        if len(f)-i<sum(not hit for c,hit in bins):return False
        if i==len(f):return True
        for j,(c,h) in enumerate(bins):
            if c>=f[i] and (not j or bins[j-1]!=(c,h)):
                g=list(bins);g[j]=(c-f[i],1)
                if rec(i+1,tuple(sorted(g))):return True
        return False
    return sum(f)<=sum(cap) and rec(0,tuple((c,0) for c in cap))

def viable(p,q):
    return any(fits(q[1],tuple(sorted(c))) for _,_,c,_ in skeletons(p,sum(q[0])))

packed=[]
for r in halves(7,9):
    nr=name(*r)
    if nr not in already:continue
    for s in halves(9,7):
        if sum(r[1])+sum(s[1])>63:continue
        if not np.all(63*weight(1,1,0)+row(*r,True)+row(*s,False)>=rhs):continue
        if viable(r,s) and viable(s,r):packed.append((r,s))
missing=[(r,s) for r,s in packed if name(*s) not in already[name(*r)]]
assert len(packed)==18 and len(missing)==1
r,s=missing[0]
print("extra packed profile",name(*r),name(*s),flush=True)

def enumerate_pair(R,B):
    halves=(R,B); E=[v[1] for v in halves]; cap=[list(v[2]) for v in halves]
    A=[v[3] for v in halves]; w=[[-1]*len(es) for es in E]
    occ=[[0]*len(c) for c in cap];hits=[[0]*len(c) for c in cap]
    leaves=0;orbits=set();pappus_pass=0; violation=Counter()
    def leaf():
        nonlocal leaves,pappus_pass
        leaves+=1
        rep=None
        for l,g in A[0]:
            for m,h in A[1]:
                a=[0]*(len(g)+len(h))
                for i,x in enumerate(g):a[x]=m[w[0][i]]
                for i,x in enumerate(h):a[len(g)+x]=l[w[1][i]]
                v=bytes(a)
                if rep is None or v<rep:rep=v
        if rep in orbits:return
        orbits.add(rep)
        V=[65536|v for v in R[0]]+[65536|(v<<7) for v in B[0]]
        V += [v|(1<<(7+j)) for v,j in zip(E[0],w[0])]
        V += [(v<<7)|(1<<i) for v,i in zip(E[1],w[1])]
        V += [(1<<i)|(1<<(7+j)) for i in range(7) for j in range(9) if not occ[0][i]>>j&1]
        L={}
        for v in V:
            for i,j in combinations(bits(v),2):
                assert (i,j) not in L
                L[i,j]=L[j,i]=v
        assert len(L)==17*16
        for X,Y in combinations([v for v in V if v.bit_count()>2],2):
            for a,b,c in combinations(bits(X&~Y),3):
                for d,e,f in permutations(bits(Y&~X),3):
                    u=L[a,e]&L[b,d]; v=L[a,f]&L[c,d]; h=L[b,f]&L[c,e]
                    if u and v and h and u!=v and not L[u.bit_length()-1,v.bit_length()-1]&h:
                        return
        pappus_pass+=1
    def dfs(left,groups):
        if not left:leaf();return
        best=(100,None,None,None)
        for t in (0,1):
            o=t^1; missing={j for j,h in enumerate(hits[o]) if not h}
            rem=w[t].count(-1)
            if rem<len(missing):return
            supports={j:[] for j in missing}
            for i,u in enumerate(E[t]):
                if w[t][i]>=0:continue
                opts=[j for j,c in enumerate(cap[o]) if c>=u.bit_count() and not occ[o][j]&u
                      and (rem!=len(missing) or j in missing)]
                if not opts:return
                if len(opts)<best[0]:best=(len(opts),t,i,opts)
                for j in opts:
                    if j in missing:supports[j].append(i)
            for j,inds in supports.items():
                if not inds:return
                if len(inds)==1:best=(1,t,inds[0],[j])
        _,t,i,opts=best;o=t^1;u=E[t][i];skip=set()
        for j in opts:
            if j in skip:continue
            skip.update(A[o][h][0][j] for h in groups[o])
            new=list(groups)
            new[o]=[h for h in groups[o] if A[o][h][0][j]==j]
            new[t]=[h for h in groups[t] if A[t][h][1][i]==i]
            w[t][i]=j;hits[o][j]+=1;cap[o][j]-=u.bit_count();occ[o][j]^=u
            for k in bits(u):occ[t][k]^=1<<j
            dfs(left-1,new)
            for k in bits(u):occ[t][k]^=1<<j
            w[t][i]=-1;hits[o][j]-=1;cap[o][j]+=u.bit_count();occ[o][j]^=u
    dfs(sum(map(len,E)),[list(range(len(G))) for G in A])
    return leaves,len(orbits),pappus_pass

total=[0,0,0]; pairs=0
for R in skeletons(r,9):
    for B in skeletons(s,7):
        v=enumerate_pair(R,B);pairs+=bool(v[0])
        total=[a+b for a,b in zip(total,v)]
print("extra nonempty skeleton pairs",pairs,"leaves/orbits/Pappus",total,flush=True)
assert pairs==2 and total[2]==0
print("b9 including all packed profiles: orbits",21755+total[1],
      "Pappus survivors",2,"realizations",0,flush=True)

# Hand-checkable determinant for the complex-only near miss.
t=sp.symbols('t')
P={0:(1,0,0),1:(0,1,0),2:(0,0,1),3:(1,1,1),4:(1,0,t),
   14:(1,1,0),5:(t,t-1,t),13:(t,t-1,2*t-1),
   7:(t,0,2*t-1),8:(2*t-1,t-1,2*t-1),10:(0,t-1,2*t-1)}
def det(i,j,k):return sp.factor(sp.Matrix([P[i],P[j],P[k]]).det())
for k,a,b,c,d in [(14,0,1,2,3),(5,4,14,1,3),(13,3,4,2,5),
                  (7,0,2,1,13),(8,7,14,1,3),(10,1,2,0,8)]:
    assert det(k,a,b)==det(k,c,d)==0
f=det(3,7,10)
assert sp.expand(f)==-3*t**2+3*t-1
print("forced determinant [3,7,10] =",f,"discriminant",sp.discriminant(f,t))
```
