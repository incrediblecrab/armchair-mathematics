```python
from functools import cache
from itertools import combinations, permutations
from collections import Counter
import sympy as sp

# Test whether the shortest branching obstruction persists after summing
# an entire exterior face, with independently arbitrary copy multiplicities.
# Pin each height outside the trivalent core to its minimum or maximum.
# Each restricted diagonal then gives 1, a binomial 1+x, or a full turn
# 1+x+xy, up to a monomial. Check this directly against Ptolemy.
@cache
def tris(a,b):
    if b-a<=2:return ((),)
    return tuple(tuple(sorted(L+R+tuple(x for x in ((a,k),(k,b)) if x[1]-x[0]>1)))
                 for k in range(a+1,b) for L in tris(a,k) for R in tris(k,b))
def canon(T,N):
    return min(tuple(sorted(tuple(sorted(((a*s+k)%N,(b*s+k)%N))) for a,b in T))
               for s in (-1,1) for k in range(N))
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b

def corefaces(T):
    n=len(T);N=n+3;U=tris(0,N-1);B=sp.zeros(n);branches=[]
    bd={(0,N-1)}|{(i,i+1) for i in range(N-1)}
    for a,b,c in combinations(range(N),3):
        F=((a,b),(b,c),(a,c))
        if not all(x in T or x in bd for x in F):continue
        if all(x in T for x in F):branches.append(tuple(T.index(x) for x in F))
        for x,y in zip(F,F[1:]+F[:1]):
            if x in T and y in T:
                i,j=T.index(x),T.index(y);B[i,j]+=1;B[j,i]-=1
    if not branches:return
    I=B.inv();cases=[]
    for core in branches:
        K=sum(1<<i for i in core)
        for j in range(n):
            col=tuple(map(int,I[:,j]))
            if any(col==tuple(s*((K>>i)&1) for i in range(n)) for s in (-1,1)):
                cases.append((j,core,K))
    if not cases:return
    zero=(0,)*n;basis=lambda j:tuple(int(i==j) for i in range(n))
    E={x:{basis(j):1} for j,x in enumerate(T)}
    E.update({x:{zero:1} for x in bd})
    def ex(x):
        if x not in E:
            a,c=x;j,(b,d)=next((j,y) for j,y in enumerate(T) if cross(x,y))
            arc=lambda i,k:tuple(sorted((i,k)))
            P=Counter()
            for u,v in ((arc(a,b),arc(c,d)),(arc(a,d),arc(b,c))):
                for f,l in ex(u).items():
                    for g,r in ex(v).items():
                        P[tuple(f[i]+g[i]-(i==j) for i in range(n))]+=l*r
            E[x]=P
        return E[x]
    X=sorted({x for t in U for x in t}-set(T));H={};path={}
    for x in X:
        F=ex(x);assert set(F.values())=={1}
        ht=[tuple(map(int,I*sp.Matrix(f))) for f in F]
        lo=tuple(map(min,zip(*ht)))
        H[x]=set()
        for h in ht:
            q=tuple(a-b for a,b in zip(h,lo));assert set(q)<={0,1}
            H[x].add(sum(int(z)<<i for i,z in enumerate(q)))
        path[x]=sum(1<<i for i,y in enumerate(T) if cross(x,y))
        assert path[x] in H[x]
    supports=set()
    for t in U:
        S=tuple(x for x in t if x in H)
        for k in range(3,len(S)+1):supports.update(combinations(S,k))
    summary=Counter();badexample=None;profiles=Counter();polys=set()
    for j,core,K in cases:
        for corner in range(1<<n):
            if corner&K:continue
            fac={}
            for x in X:
                A=sorted((m&K for m in H[x] if not (m^corner)&(path[x]&~K)),key=int.bit_count)
                if not A:continue
                seq=tuple(a^b for a,b in zip(A,A[1:]))
                assert len(seq)<=2 and all(u.bit_count()==1 for u in seq)
                assert all(a&b==a for a,b in zip(A,A[1:]))
                fac[x]=tuple(s.bit_length()-1 for s in seq)
            pairs=set(z for z in fac.values() if len(z)==2)
            cycles=[p for p in permutations(core) if p[0]==min(core) and
                    pairs<={(p[t],p[(t+1)%3]) for t in range(3)}]
            assert cycles
            cyc=cycles[0]
            for S in supports:
                if not all(x in fac for x in S):continue
                F={fac[x] for x in S}
                if sum(len(z)==2 for z in F)!=3:continue  # split without all three turns
                bins={z[0] for z in F if len(z)==1}
                profiles[len(bins)]+=1
                # Rotate x,y,z so a missing binary type would be the
                # wraparound color pair (C,tA). The other two binary
                # rows have supports {A,B} and {B,C}.
                if len(bins)==3:
                    summary["not certified"]+=1
                    if badexample is None:badexample=(T,T[j],cyc,corner,S,tuple(fac[x] for x in S))
                else:summary["permanent"]+=1
                polys.add(tuple(sorted(tuple(cyc.index(i) for i in z) for z in F if z)))
    print("seed",T,"directions",[T[j] for j,_,_ in cases],
          "three-full-turn support/corner/directions by number of distinct binomials",dict(profiles),
          "certificates",dict(summary),"first uncovered",badexample,flush=True)
    return summary,polys

# Algebra of the certificate: x=B/A, y=C/B, z=t*A/C.
# Up to row monomials the three full turns become
# A+B+C, t*A+B+C, t*A+t*B+C (the unmarked/marked order is nested).
# With at most two binary types rotate the cut to leave only A+B and B+C.
# These are limits of the same monotone-column permanent: per row its
# marked entries are t and its unmarked entries are lambda_i. For A+B,
# mark its prefix, take lambda_i=0, strip t. For B+C mark A, divide
# the row by lambda_i and let lambda_i tend to infinity. Color totals
# fixed by the two transverse heights mean the corresponding repeated-
# column permanent is the entire t-row, not one signing fiber.
globalstats=Counter()
for n in (4,6):
    allp=set();st=Counter();N=n+3
    for T in sorted(t for t in tris(0,N-1) if t==canon(t,N)):
        r=corefaces(T)
        if r:
            st.update(r[0]);allp.update(r[1])
    print("rank",n,"counts",dict(st),"distinct normalized core factor-type profiles",len(allp),flush=True)

# Independent exact verification of real-rootedness of entire rows, also
# testing the profile with all three binaries even if not geometrically
# realizable. Products are small here; real roots are counted by Sturm,
# with square-free factorization so repeated roots are not lost.
t=sp.Symbol("t")
for powers in ((1,1,1,1,1,0),(2,3,4,3,2,0),(2,3,4,3,0,2),
               (1,1,1,1,1,1),(2,3,4,2,3,4),(1,3,5,4,2,3)):
    P={(0,0,0):1}
    patterns=((0,1,3),(0,2,6),(0,4,5),(0,1),(0,2),(0,4))
    for f,k in zip(patterns,powers):
        for _ in range(k):
            Q=Counter()
            for h,v in P.items():
                for m in f:Q[tuple(a+(m>>i&1) for i,a in enumerate(h))]+=v
            P=Q
    lines={}
    for (x,y,z),c in P.items():
        lines.setdefault((x-z,y-z),{})[z]=c
    count=bad=0;worst=None
    for key,F in lines.items():
        a=min(F);d=max(F)-a
        if d<2:continue
        p=sp.Poly.from_list([F.get(i+a,0) for i in range(d,-1,-1)],t)
        real=sum(k*g.count_roots(-sp.oo,0) for g,k in p.sqf_list()[1])
        count+=1;bad+=int(real!=d)
        if real!=d and worst is None:worst=(key,p.as_expr(),real)
    print("powers full turns then binaries",powers,"Sturm-tested rows",count,
          "nonreal rows",bad,"first",worst,flush=True)
```
