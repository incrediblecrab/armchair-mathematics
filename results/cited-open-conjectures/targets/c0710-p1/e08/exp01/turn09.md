```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod
from sympy import factorint

def put(D,z):
    while z:
        j=z.bit_length()-1
        if j not in D:
            D[j]=z
            return
        z ^= D[j]

@lru_cache(None)
def primes(n):
    return tuple(map(int,factorint(n)))

def lc(n,p):
    assert n
    b=0
    while n%p==0:
        n//=p
        b ^= 1
    return 4*b+(n%8)//2 if p==2 else 2*b+int(pow(n%p,(p-1)//2,p)!=1)

@lru_cache(None)
def perp(w,L):
    return tuple(h for h in range(1,1<<(2*w)) if
                 all((h&v).bit_count()%2==0 for v in L))

@lru_cache(None)
def selmer(A,B):
    roots=(0,-A,-B)
    G=(-1,)+tuple(sorted({2,*primes(A),*primes(B),*primes(B-A)}))
    m=len(G)
    D={}
    put(D,1|(1<<m))
    for p in G[1:]:
        w=3 if p==2 else 2
        E={}
        for r in roots:
            z=[r-s if r!=s else prod(r-t for t in roots if t!=r) for s in roots[:2]]
            put(E,lc(z[0],p)|(lc(z[1],p)<<w))
        def acc(z):
            if 0 not in z:
                a,b,c=(lc(t,p) for t in z)
                if a^b^c==0:
                    put(E,a|(b<<w))
        if p==2:
            for u in (1,3,5,7):
                acc([u-4*s for s in roots])
        pk=1
        for _ in range(33):
            if len(E)==w: break
            for r in roots:
                for u in range(1,8 if p==2 else p):
                    if u%p: acc([r+u*pk-s for s in roots])
                    if len(E)==w: break
                if len(E)==w: break
            pk*=p
        assert len(E)==w
        z=[lc(g,p) for g in G]
        cols=z+[v<<w for v in z]
        for h in perp(w,tuple(sorted(E.values()))):
            put(D,sum(((h&v).bit_count()%2)<<j for j,v in enumerate(cols)))
    free=[j for j in range(2*m) if j not in D]
    vectors=[0]
    for j in free:
        v=1<<j
        for k,r in sorted(D.items()):
            v |= ((v&r).bit_count()%2)<<k
        assert all((v&r).bit_count()%2==0 for r in D.values())
        vectors += [z^v for z in vectors]
    def decode(b):
        return prod(g for j,g in enumerate(G) if (b>>j)&1)
    mask=(1<<m)-1
    classes=[(decode(v&mask),decode(v>>m),decode((v&mask)^(v>>m))) for v in vectors]
    return len(free)-2,classes

def twice(x,A,B):
    if x is None or x in (0,-A,-B): return None
    return (x*x-A*B)**2/(4*x*(x+A)*(x+B))

def infinite(x,A,B):
    h=twice(F(x),A,B)
    k=twice(h,A,B)
    return k is not None and k not in (0,-A,-B) and k!=h

def sq(z):
    return z>=0 and isqrt(z)**2==z

def qsq(z):
    return sq(z.numerator) and sq(z.denominator)

def simplify(A,B):
    f=prod(int(p)**(int(v)//2) for p,v in factorint(gcd(A,B)).items())
    return A//(f*f),B//(f*f)

@lru_cache(None)
def witness(A,B,K,Dmax):
    roots=(0,-A,-B)
    rankcap,C=selmer(A,B)
    if not rankcap: return None
    for n in range(-B,3501) if B<=3500 else range(1,3501):
        f=n*(n+A)*(n+B)
        if f>0 and sq(f) and infinite(n,A,B):
            return n,1,isqrt(f)
    # Search the actual local Kummer subspace. For a point x=n/d² of
    # class b, n-r_i d² = b_i k_i². Try the smallest-height coordinate
    # ranges on all three factors; a missing point proves nothing.
    for d in range(1,Dmax+1):
        dd=d*d
        for b in C:
            for i,bi in enumerate(b):
                j=(i+1)%3
                k=(i+2)%3
                cj=(roots[i]-roots[j])*dd
                ck=(roots[i]-roots[k])*dd
                bj,bk=b[j],b[k]
                if gcd(d,bi)!=1: continue
                for u in range(1,K+1):
                    if gcd(u,d)!=1: continue
                    v=bi*u*u
                    a,t=divmod(v+cj,bj)
                    if t or not sq(a): continue
                    a,t=divmod(v+ck,bk)
                    if t or not sq(a): continue
                    n=roots[i]*dd+v
                    f=n*(n+A*dd)*(n+B*dd)
                    if f>0 and sq(f) and infinite(F(n,dd),A,B):
                        return n,d,isqrt(f)

counts=Counter()
undone=[]
for L in range(5,57):
    for i,j in combinations(range(1,(L+1)//2),2):
        if gcd(i,j,L)!=1: continue
        a,b=i*(L-i),j*(L-j)
        A,B=simplify(a,b)
        r,_=selmer(A,B)
        if r==0:
            s1='zero'
        elif witness(A,B,20,5):
            s1='positive'
        else:
            s1='undetermined'
        u,v=L-2*i,L-2*j
        c,e=a*v*v,b*u*u
        x=F((u*v)**2,4)
        assert qsq(x*(x+c)*(x+e))
        if infinite(x,c,e):
            s2='positive'
        else:
            C,D=simplify(c,e)
            r2,_=selmer(C,D)
            if r2==0:
                s2='zero'
            elif witness(C,D,20,5):
                s2='positive'
            else:
                s2='undetermined'
        counts[s1,s2]+=1
        if 'zero' not in (s1,s2) and 'undetermined' in (s1,s2):
            undone.append((L,i,j,A,B,s1,s2))
print("first pass, primitive sextets by (first curve,second curve):",sorted(counts.items()),
      "unsettled for rank-zero filtering:",len(undone),flush=True)

remaining=[]
for L,i,j,A,B,s1,s2 in undone:
    t1,t2=s1,s2
    if t1=='undetermined' and witness(A,B,100,18): t1='positive'
    if t2=='undetermined':
        u,v=L-2*i,L-2*j
        C,D=simplify(i*(L-i)*v*v,j*(L-j)*u*u)
        if witness(C,D,100,18): t2='positive'
    counts[s1,s2]-=1
    counts[t1,t2]+=1
    if 'undetermined' in (t1,t2):
        remaining.append((L,i,j,t1,t2))
print("final certified status counts:",sorted((k,n) for k,n in counts.items() if n))
print("sextets still potentially excludable by proving a further rank zero:",
      len(remaining),"by unresolved curve:", sorted(Counter((a,b) for _,_,_,a,b in remaining).items()))
print("first 30 remaining normalized (diameter,i,j,curve statuses):",remaining[:30])
print("total distinct translated sextets potentially affected by these remaining cases:",
      sum(57-d*L for L,i,j,t1,t2 in remaining for d in range(1,56//L+1)))
```
