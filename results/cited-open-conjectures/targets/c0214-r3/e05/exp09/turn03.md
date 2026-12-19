```python
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import comb, lcm

@lru_cache(None)
def derivative_weights(D):
    # For p of degree <= D, [t] sum_{x=0}^{t-1}p(x)
    # equals sum_{i=0}^D (-1)^i p(i) sum_{r=i}^D binom(r,i)/(r+1).
    den = lcm(*range(1, D+2))
    weights = tuple((-1)**i * sum(comb(r,i)*(den//(r+1))
                                  for r in range(i,D+1)) for i in range(D+1))
    return den, weights

@lru_cache(None)
def tail_cofactors(tail, mparity):
    # At t=0 there are only h-1 free start heights for h free paths.
    # Of the sink columns, only the last h-1 are nonzero on these starts.
    h = len(tail)+1
    n = h-1+(h%2)
    T = [[0]*n for _ in range(n)]
    pref = [0]*(h-1)
    for u in reversed(range(h-1)):
        B = [comb(L-1+u+i-(h-2), L-1) for i,L in enumerate(tail)]
        for i in range(h-1):
            for j in range(i+1,h-1):
                T[i][j] += pref[i]*B[j]-pref[j]*B[i]
        pref = [x+y for x,y in zip(pref,B)]
    if h%2:
        for i in range(h-1):
            T[i][-1] = pref[i]

    @lru_cache(None)
    def pf(S):
        if not S:
            return 1
        return sum((-1)**(r-1)*T[S[0]][S[r]]*pf(S[1:r]+S[r+1:])
                   for r in range(1,len(S)))
    # These are signed first-sink cofactors of the original path Pfaffian.
    # The fixed-source pivot block on sinks 2,...,m+1 has determinant 1.
    cs = [(-1)**(mparity+2+i) * pf(tuple(j for j in range(n) if j!=i))
          for i in range(n)]
    return tuple(cs[:h-1]), cs[-1] if h%2 else 0

def linear(lam,mu):
    k,m = len(lam),len(mu)
    h = k-m
    assert h>0 and all(x>y for p in (lam,mu) for x,y in zip(p,p[1:]))
    assert all(lam[i]>mu[i] and lam[i+1]>=mu[i] for i in range(m))
    last, dummy = tail_cofactors(lam[m+1:],m%2)
    a = [0]*(m+1)+list(last)
    # The remaining cofactors are in the nullspace of the fixed-source
    # matrix at t=0. Its first nonzero entry in row i is a unit at i+1.
    for i in reversed(range(m)):
        a[i+1] = -sum(a[j]*comb(lam[j]-mu[i]+j-i-1,j-i-1)
                      for j in range(i+2,k) if a[j] and lam[j]>=mu[i])

    # The first sink row vanishes at t=0. Only its derivative contributes.
    # Fixed-source cofactors in that row vanish: they would need h
    # disjoint free starts from only h-1 available heights.
    L = lam[0]
    terms = [(j,lam[j],coef) for j,coef in enumerate(a) if coef]
    D = max([L-1]+[L+v-1 for _,v,_ in terms])
    den, weights = derivative_weights(D)
    total = 0
    for x,wt in enumerate(weights):
        # q=h-1+x counts height from the highest potential free start.
        # B_j(q)=binom(v-1+x+j-m,v-1); its sum below q is binom(...,v).
        n1 = L-1+x-m
        B1, S1 = comb(n1,L-1), comb(n1,L)
        if not (B1 or S1):
            continue
        val = dummy*B1
        for j,v,coef in terms:
            z = v-1+x+j-m
            val += coef*(B1*comb(z,v)-S1*comb(z,v-1))
        total += wt*val
    return Fraction(total,den)

def blocks(c,a,w,b,v):
    right = b+a+c
    mid = right-1
    top = mid+w-2
    rows = ([(top,top+v-1)]*b + [(mid,mid+w-1)]*a
            + [(i,right) for i in range(b+a+1,right+1)])
    return (tuple(r-i+1 for i,(_,r) in enumerate(rows,1)),
            tuple(l-i for i,(l,_) in enumerate(rows,1) if l>i))

core = ((13,12,11,9,8,7,6,5,4,3,2),(7,3,2))
def strip(E,N):
    C,R = N+15,N+15+E
    rows = [(R-1,R)]*N+[(C-1,R)]*2
    return (tuple(r-i+1 for i,(_,r) in enumerate(rows,1))+core[0],
            tuple(l-i for i,(l,_) in enumerate(rows,1))+core[1])

controls = [
    (blocks(5,3,5,2,4),Fraction(147571,8562829275)),
    (blocks(6,3,5,2,4),Fraction(37046483,4512611027925)),
    (blocks(5,4,5,2,4),Fraction(75418787,9025222055850)),
    (core,Fraction(274649,4461857400)),
    (strip(4,3),Fraction(56963219153,554093421106024800)),
    (strip(8,6),Fraction(811751098241,1109792964358363685400)),
]
for shape,want in controls:
    got = linear(*shape)
    assert got==want,(shape,got,want)
print("First-row derivative matched all six full interpolation controls.",flush=True)

def scan(name, axes, build):
    vals = {}
    for p in product(*axes):
        shape = build(*p)
        z = vals[p] = linear(*shape)
        if z<=0:
            print("NONPOSITIVE",name,p,shape,z,flush=True)
            if z<0:
                return
    p = min(vals,key=vals.get)
    shape = build(*p)
    print(name,"tested",len(vals),"positive",sum(z>0 for z in vals.values()),
          "minimum",p,vals[p],"cells",sum(shape[0])-sum(shape[1]),
          "endpoints",shape,flush=True)
    for i,axis in enumerate(axes):
        successor = dict(zip(axis,axis[1:]))
        pairs = [(z,vals[p[:i]+(successor[p[i]],)+p[i+1:]])
                 for p,z in vals.items() if p[i] in successor]
        print("axis",i,"strict decreases",sum(y<x for x,y in pairs),
              "of",len(pairs),flush=True)

scan("rectangle-rectangle-staircase",
     (range(3,8),range(2,6),range(3,8),range(1,5),range(3,8)),blocks)
runs = (*range(1,21),24,32)
scan("bent strip",(runs,runs),strip)
```
