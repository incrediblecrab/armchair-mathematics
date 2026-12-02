```python
from math import comb
from functools import cache
from collections import Counter
import sympy as sp

# Obtain a short symbolic certificate for two projective lines, k=1, R=5.
q,p,Q,P,S,T = sp.symbols("q p Q P S T", integer=True)
def inclusion(u,h,z):
    return z+1 if (u,h)==(2,1) else 1

def spanning(u,j,z):
    if u<2:
        return int(u==j)
    return sp.prod(z+1-i for i in range(j))/sp.factorial(j) if j>=2 else 0

def factor(gap,aug):
    d=gap-1+aug
    return tuple((-1)**(gap+1+i)*comb(d-i,i) for i in range(d//2+1))

def finish(rows,r,aug):
    out=[0]*((r-1+aug)//2+1)
    for j in range(r):
        for i,c in enumerate(rows[j]):
            for h,w in enumerate(factor(r-j,aug)):
                out[i+h]+=w*c
    return tuple(sp.expand(x) for x in out)

@cache
def boolean(j):
    if not j: return (1,)
    return finish([[comb(j,i)*c for c in boolean(i)] for i in range(j)],j,1)

sat={}
for u,v in sorted(((u,v) for u in range(3) for v in range(3)),key=sum):
    if max(u,v)<2:
        continue
    r=u+v+1
    rows=[]
    for j in range(r):
        c=0
        # The low-nullity sets are exactly the independent sets of N.
        for h in range(u+1):
            l=j-h
            if 0<=l<=v:
                c+=inclusion(u,h,q)*inclusion(v,l,p)*spanning(h,h,q)*spanning(l,l,p)
        rows.append([c*b for b in boolean(j)])
    for (h,l),F in sat.items():
        if h<=u and l<=v:
            w=inclusion(u,h,q)*inclusion(v,l,p)
            for i,c in enumerate(F):
                rows[h+l+1][i]+=w*c
    if (u,v)==(2,2):
        g=finish(rows,r,0)
    else:
        sat[u,v]=finish(rows,r,1)
assert tuple(c.subs({q:2,p:4}) for c in g)==(22,333,190)
for label,F in zip(("gamma0","gamma1","gamma2","-16 Gamma(-1/4)"),
                   (*g,4*g[1]-16*g[0]-g[2])):
    shifted=sp.expand(F.subs({q:Q+2,p:P+2}))
    sym,rem,sub=sp.symmetrize(shifted,[Q,P],formal=True)
    assert rem==0
    sym=sp.expand(sym.subs({sub[0][0]:S,sub[1][0]:T}))
    print("two lines k=1 R=5;",label,"in S=q+p-4,T=(q-2)(p-2):",sym)
    assert all(c>0 for c in sp.Poly(sym,S,T).coeffs())

# Complete the k >= R-2 regime with the very same strict separators:
# every set of size >=2 has N-rank >=2, hence the truncation is uniform.
pr={5:[(1,4)],6:[(25,256)],7:[(11,256),(19,32)],8:[(5,256),(1,4)],
    9:[(9,2048),(17,128),(31,32)],10:[(9,2048),(19,256),(7,16)],
    11:[(9,4096),(23,512),(1,4),(23,16)],
    12:[(17,16384),(7,256),(5,32),(11,16)],
    13:[(1,512),(1,32),(1,8),(1,2),(3,1)],
    14:[(1,1024),(1,64),(3,32),(1,4),(5,4)],
    15:[(1,1024),(3,256),(1,16),(3,16),(3,4),(4,1)],
    16:[(1,2048),(1,128),(3,64),(1,8),(3,8),(3,2)]}

@cache
def euler(j):
    if j<=1: return (1,)
    a=euler(j-1)
    return tuple(((h+1)*a[h] if h<len(a) else 0)
                 +((j-h)*a[h-1] if h else 0) for h in range(j))

def uniform(n,r):
    H=[comb(n-1,r-1)]+[0]*(r-1)
    for j in range(r-1):
        w=comb(n,j)*comb(n-j-1,r-j-1)
        for i,c in enumerate(euler(j)):
            for h in range(1,r-j):
                H[i+h]+=c*w
    assert H==H[::-1]
    d=r-1
    g=[]
    for i in range(d//2+1):
        g.append(H[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)

for r,probes in pr.items():
    d=r-1
    m=d//2
    tail=[uniform(n,r) for n in range(r,r+d+2)]
    coeff=[]
    while tail:
        coeff.append(tail[0])
        tail=[tuple(b-a for a,b in zip(row,nxt)) for row,nxt in zip(tail,tail[1:])]
    assert not any(coeff.pop())
    bad=Counter()
    for l,g in enumerate(coeff):
        tests=[g[0],g[-1]]+[sum((-1)**(j+i)*n**j*den**(m-j)*c for j,c in enumerate(g))
                              for i,(n,den) in enumerate(probes,1)]
        for ix,w in enumerate(tests):
            if w<0 or (w==0 and l==0):
                bad[ix]+=1
    print("uniform rank, nonzero Newton terms, failed endpoint/probe signs:",
          r,sum(any(g) for g in coeff),dict(bad))
print("bounded-dimension totals:",sum((100,99,96,90,80,66,50,34,20,10,4,1)),
      sum((16370,21784,27264,32136,35634,36834,35152,30409,23024,14602,7300,2251)))
print("unbounded-dimension nonuniform chart totals:",
      sum((5572,5672,10248,10560,10660,73696,176007,405045,879807)))
```
