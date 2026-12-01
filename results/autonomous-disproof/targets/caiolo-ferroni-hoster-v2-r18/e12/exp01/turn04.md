```python
from itertools import combinations_with_replacement
from functools import lru_cache
from math import comb
from fractions import Fraction
from time import monotonic

@lru_cache(None)
def gauss(n,k,q):
    if k<0 or k>n: return 0
    if k==0 or k==n: return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

def conv(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        if c:
            for j,d in enumerate(b): v[i+j]+=c*d
    return v

def add(a,b,c):
    for j,d in enumerate(b): a[j]+=c*d

def gamma(a,n):
    b=a.copy()
    g=[]
    for j in range(n//2+1):
        g.append(b[j])
        for k in range(n-2*j+1): b[j+k]-=g[-1]*comb(n-2*j,k)
    assert not any(b)
    return g

T=[[(-1)**p]*(p+1) for p in range(8)]
def pencil(q,sizes):
    # Delete the union of s_i hyperplanes with normals in the i-th
    # independent coordinate plane. Any proper hyperplane section of a
    # surviving subspace, together with the deletions, cannot cover it.
    assert sum(sizes)<q and max(sizes)<=q+1
    w=[1]
    for s in sizes:
        if s: w=conv(w,[1,-s,s-1])
    n=[1]+[sum(c*gauss(6-i,k,q) for i,c in enumerate(w)) for k in range(1,7)]
    assert min(n)>0 and n[6]==1
    up=[[int(i==j) if j<=i else n[j] if i==0 else gauss(6-i,j-i,q)
         for j in range(7)] for i in range(7)]
    J=[]
    for j in range(7):
        a=[int(j==0)]+[0]*j
        for i in range(j): add(a,conv(J[i],T[j-i]),-up[i][j])
        J.append(a)
    H=[None]*7
    G=[None]*7
    for i in reversed(range(7)):
        k=6-i
        h=[0]*k+[(-1)**k]
        for j in range(i+1,7): add(h,conv(T[j-i],H[j]),-up[i][j])
        H[i]=h
        b=h.copy()
        for j in range(i+1,7): add(b,H[j],(-1)**(j-i)*up[i][j])
        G[i]=gamma(conv(J[i],b),6)
    assert not any(G[5]) and G[6]==gamma(J[6],6)
    return G,gamma(H[0],5),n

def at(G,Q):
    return [sum(c*Q**i for i,c in enumerate(v)) for v in zip(*G)]

def disc(g):
    a,b,c,d=g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def differences(v):
    out=[]
    while v:
        out.append(v[0])
        v=[b-a for a,b in zip(v,v[1:])]
    return out

def sturm(g):
    g=list(map(Fraction,g))
    h=[i*g[i] for i in range(1,len(g))]
    seq=[g]
    while h:
        seq.append(h)
        v=g.copy()
        while len(v)>=len(h):
            k=len(v)-len(h); c=v[-1]/h[-1]
            for j,z in enumerate(h): v[k+j]-=c*z
            while v and not v[-1]: v.pop()
        g,h=h,[-z for z in v]
    def var(v):
        s=[z>0 for z in v if z]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return len(seq[-1])-1,var([a[-1]*(-1)**(len(a)-1) for a in seq]),var([a[0] for a in seq])

P=[1428350390009446,880475101607016,98807287646238]
G,h,n=pencil(11,(5,2,2))
print("three-pencil reconstruction: flat counts",n,"gamma",h,"matches logged P?",h==P,flush=True)
print("J gamma",G[-1],"Sturm (gcd degree,V(-inf),V(0))",sturm(G[-1]),flush=True)
for Q in [11,121,1331]:
    g=at(G,Q)
    print("Q",Q,"gamma",g,"Sturm",sturm(g),flush=True)

def certificate(s):
    # Fixed sizes. Every Q-coefficient is a linear combination of base
    # flag counts, hence polynomial in q of degree <= binom(6,2)=15.
    # After Q=q+v the q-degree is <=21 for gamma, <=84 for its discriminant.
    # The v-degrees are <=6 and <=24, respectively.
    q0=max(2,sum(s)+1)
    tables=[[] for _ in range(5)]
    for q in range(q0,q0+86):
        G,_,_=pencil(q,s)
        z=[at(G,q+j) for j in range(26)]
        for i in range(4):
            row=differences([g[i] for g in z[:8]])
            assert row.pop()==0
            tables[i].append(row)
        row=differences([disc(g) for g in z])
        assert row.pop()==0
        tables[4].append(row)
    summary=[]
    for i,tab in enumerate(tables):
        allcoef=[]
        for col in zip(*tab):
            bound=84 if i==4 else 21
            ds=differences(list(col))
            assert not any(ds[bound+1:])
            allcoef.extend(ds[:bound+1])
        summary.append((tab[0][0]>0,min(allcoef)>=0,sum(v>0 for v in allcoef)))
    # The top v coefficients are exactly J's coefficients/discriminant,
    # scaled by a positive factorial in the forward-difference basis.
    assert all(tab[0][-1]>0 for tab in tables)
    return q0,summary

start=monotonic()
ok=[]; failed=[]
for s in combinations_with_replacement(range(10),3):
    if sum(s)>9: continue
    L,summary=certificate(s)
    if all(pos and nn for pos,nn,_ in summary):
        ok.append(s)
    else:
        failed.append((s,summary))
    if s==(2,2,5):
        print("logged pencil: q threshold",L,"(positive constant, nonnegative differences, #positive)",summary,flush=True)
print("fixed pencil triples, sum <=9: all q>=max(2,sum+1), all integer Q>=q;",
      "certified",len(ok),"uncertified",failed,"elapsed",round(monotonic()-start,2),flush=True)
```
