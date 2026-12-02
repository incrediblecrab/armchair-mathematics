```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from math import comb, factorial
import sympy as sp

# A controlled incidence switch preserving BOTH margins of I itself, as
# well as the ordinary line-size and plane-size histograms.
sizes = (7,8,8,9)
n = sum(sizes)
r = n-4
d = (r-1)//2
T = ((0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6))
F = ((0,1,2,3),(0,4,5,6))
E = tuple(1<<j for j in range(n))

def config(pattern):
    # N is the rank-4 truncation of a direct sum of 4 rank-3 matroids.
    # In each summand the indicated long lines are completed by ordinary pairs.
    blocks = []
    internal = []
    start = 0
    for b,gadget in zip(sizes,pattern):
        pts = E[start:start+b]
        blocks.append(sum(pts))
        ls = [sum(pts[i] for i in v) for v in gadget]
        assert all((u&v).bit_count()<=1 for u,v in combinations(ls,2))
        internal.append(ls+[u|v for u,v in combinations(pts,2)
                            if not any((u|v)&l==(u|v) for l in ls)])
        start += b
    L = set(l for ls in internal for l in ls)
    P = set(blocks)
    for i,j in combinations(range(4),2):
        ps = [e for e in E if e&blocks[i]]
        qs = [e for e in E if e&blocks[j]]
        L.update(p|q for p in ps for q in qs)
        P.update(l|q for l in internal[i] for q in qs)
        P.update(l|p for l in internal[j] for p in ps)
    for ids in combinations(range(4),3):
        P.update(map(sum,product(*([e for e in E if e&blocks[i]] for i in ids))))
    pair = {}
    collinear = set()
    for l in L:
        pts = [e for e in E if l&e]
        for x,y in combinations(pts,2):
            assert x|y not in pair
            pair[x|y]=l
        collinear.update(map(sum,combinations(pts,3)))
    assert len(pair)==comb(n,2)
    I = Counter()
    seen = set()
    for p in P:
        pts = [e for e in E if p&e]
        lines = {pair[x|y] for x,y in combinations(pts,2)}
        assert all(l&p==l for l in lines)
        I.update((l.bit_count(),p.bit_count()) for l in lines)
        for u in map(sum,combinations(pts,3)):
            if u not in collinear:
                assert u not in seen
                seen.add(u)
    assert len(seen)+len(collinear)==comb(n,3)
    return I,Counter(l.bit_count() for l in L),Counter(p.bit_count() for p in P)

I,L,P = config((T,F,F,T))
J,L1,P1 = config((F,T,T,F))
assert L==L1 and P==P1
def marg(I,k):
    c=Counter()
    for cell,v in I.items(): c[cell[k]]+=v
    return c
assert marg(I,0)==marg(J,0) and marg(I,1)==marg(J,1)
delta={k:I[k]-J[k] for k in sorted(I.keys()|J.keys()) if I[k]!=J[k]}
print("Line and plane sizes:",sorted(L.items()),sorted(P.items()))
print("Identical row/column sums of incidence counts:",sorted(marg(I,0).items()),sorted(marg(I,1).items()))
print("Table difference:",delta)

shift=factorial(n).bit_length()+1
B=1<<shift
h=[1,1]
for j in range(2,r+1): h.append(h[-1]-B*h[-2])

def nested(n,a,b):
    cap=(a,b-a,n-b)
    def dr(s):
        i,j,k=s
        return min(r,i+j+k,n-a-2+i,n-b-1+i+j)
    flat=sorted(((s,dr(s)) for s in product(*(range(c+1) for c in cap))
                 if all(s[i]==cap[i] or dr(s[:i]+(s[i]+1,)+s[i+1:])>dr(s)
                        for i in range(3))),key=lambda z:z[1])
    D={}
    for s,k in flat:
        if not k:
            D[s]=1
            continue
        i,j,l=s
        acc=0
        for (u,v,w),z in D.items():
            if u<=i and v<=j and w<=l:
                g=k-dr((u,v,w))-int(k==r)
                acc+=comb(i,u)*comb(j,v)*comb(l,w)*z*h[g]
        if k!=r:
            D[s]=-acc
        else:
            acc*=(-1)**(r+1)
            assert acc>0
            c=tuple((acc>>(shift*z))&(B-1) for z in range(d+1))
            assert sum(c)<=factorial(n) and sum(x*B**i for i,x in enumerate(c))==acc
            return c
    raise AssertionError("no dual top")

@lru_cache(None)
def weight(a,b):
    row=Counter()
    row[a,b]+=1
    row[2,b]+=comb(b,2)-comb(a,2)
    row[a,a+1]+=n-b
    row[2,a+1]+=a*(n-b)
    row[2,3]+=3*(comb(n,3)-comb(b,3)-(n-b)*comb(a,2))
    diag=row.pop((a,b))
    v=list(nested(n,a,b))
    for k,m in row.items():
        if m:
            for i,c in enumerate(weight(*k)): v[i]-=m*c
    return tuple(Q(x,diag) for x in v)

def gamma(I):
    g=tuple(sum(v*weight(*k)[j] for k,v in I.items()) for j in range(d+1))
    assert all(c.denominator==1 and c>0 for c in g)
    return tuple(map(int,g))

g,f=gamma(I),gamma(J)
t=sp.symbols('t')
def poly(g):
    return sp.Poly.from_list(list(reversed(g)),gens=t,domain='ZZ')
print("Gamma coefficient vectors for TFFT and FTTF, ascending:")
print(g); print(f)
print("G(TFFT)-G(FTTF), factored:",sp.factor((poly(g)-poly(f)).as_expr()))
print("Coefficient indices attaining the largest relative change:",
      max((Q(abs(x-y),min(x,y)),i) for i,(x,y) in enumerate(zip(g,f))))
sep=[Q(v) for v in ('-4','-11/8','-9/16','-5/16','-11/64','-11/128',
                      '-11/256','-9/512','-3/512','-9/8192','-5/65536','-1/4194304')]
def ev(g,v):
    a=0
    for c in g[::-1]: a=a*v+c
    return a
assert len(sep)==d-1
for a in (g,f):
    signs=[(-1)**d]+[1 if ev(a,s)>0 else -1 if ev(a,s)<0 else 0 for s in sep]+[1]
    assert all(x*y==-1 for x,y in zip(signs,signs[1:]))
print("Exact common isolating endpoints:",",".join(map(str,sep)))
print("Both gamma polynomials have",d,"distinct negative roots.")
```
