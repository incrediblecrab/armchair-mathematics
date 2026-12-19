```python
from math import comb
from functools import cache
from collections import Counter

@cache
def ci(v,q=0):
    p=[1]
    for k in (2,)*q+(3,)*(v-q):
        p=[sum(p[j-i] for i in range(k) if 0<=j-i<len(p)) for j in range(len(p)+k-1)]
    return tuple(p)

@cache
def grow(x,i):
    if i==0: return 5 if x else 0
    n=x; y=0
    for j in range(i,0,-1):
        if not n: break
        k=j
        while comb(k+1,j)<=n: k+=1
        n-=comb(k,j); y+=comb(k+1,j+1)
    return y-int(i>=2 and x>0)

@cache
def step(P,i,x,y):
    if i>=len(P)-1:
        return 0<=x<=(P[i] if i<len(P) else 0) and y==0
    return (0<=x<=P[i] and 0<=y<=P[i+1] and y<=grow(x,i)
            and P[i]-x<=grow(P[i+1]-y,len(P)-2-i))

def fits(h,P):
    h=h+(0,)*max(0,len(P)-len(h))
    return h[0]==1 and min(h)>=0 and all(step(P,i,h[i],h[i+1]) for i in range(len(h)-1))

def ht(v,n):
    return next(q for q in range(v+1) if comb(v+1,2)-comb(v-q+1,2)>=n)

def ok(h):
    if h[0]!=1 or min(h)<0: return False
    v=h[1]; n=comb(v+1,2)-h[2]
    return v<=5 and n>=0 and fits(h,ci(v,ht(v,n)))

U,V,M=ci(5),ci(4),ci(5,1)

# Any terminal row missing even one quadric in five variables fits M,
# including one with a linear relation. It has terminal entry h7=7.
print("If h2<15, admissible h6<=7 in (2,3,3,3,3):",
      [d for d in range(8) if step(M,6,d,7)])
print("Obstruction in its reflected link (degree 2 -> 3):",
      (M[7]-7, M[6]-7), "max next",grow(M[7]-7,2))

# Reversed flag increments are cyclic quotients, with embedding dimensions
# adding to the terminal h6. Bound their degree 5 by ci(v)[5].
def compositions(n,k):
    if k==1:
        yield (n,); return
    for x in range(n+1):
        for t in compositions(n-x,k-1): yield (x,)+t

def at(P,i): return P[i] if i<len(P) else 0
for v in (4,5):
    extra=max(sum(at(ci(w),5) for w in c) for d in range(8-v)
              for c in compositions(d,6))
    print("first-row embedding dimension",v,
          "maximum increase in h2 after first row",extra,
          "required principal h2 at least",15-extra,
          "principal h2 upper",comb(v+1,2))
print("Consequently every low-shadow flag has first v=5 and principal h2=h5=15.")

# Test unrestricted point-side degree-four splitting for EVERY possible
# pure b3, including s_I > 8 when I3 properly contains T.
def max4(b3,link):
    vals=[]
    for s in range(16):
        d2=15-s; c3=b3-d2
        if not 0<=c3<=V[3]: continue
        d3=min(b3,grow(d2,2))
        c4=max(c for c in range(V[4]+1) if
               (step(V,3,c3,c) if link else c<=grow(c3,3)))
        vals.append((d3+c4,s))
    return max(v for v,s in vals),[s for v,s in vals if v==max(z for z,t in vals)]
for b3 in range(19,24):
    print("b3, maximal b4 (plain and reflected section bounds):",
          b3,max4(b3,False),max4(b3,True))

g=(1,5,15,15,15,15,5,1)
def alt(c):
    return [g]+[g[:6]+(5+c,j) for j in range(2,8)]
def reflect(h):
    return tuple(u-x for u,x in zip(U,(h+(0,)*(11-len(h)))[::-1]))

# Audit both generator orders for each reverse increment against the same
# general principal row, including its Gorenstein link and all seven
# unrestricted quartic shadows. A numerical witness is not an algebra.
def audit(H):
    prev=(0,)*8
    for j,h in enumerate(H,1):
        inc=tuple(y-x for x,y in zip(prev,h))[::-1]
        lnk=tuple(x-y for x,y in zip(g,inc[::-1]))
        if not (ok(h) and fits(h,U) and ok(inc) and fits(inc,U)
                and all(x<=y for x,y in zip(inc,g))
                and all(y<=j*x for x,y in zip(g,h))
                and (j==1 or (ok(lnk) and fits(lnk,U)))):
            return False
        prev=h
    return True
def j4passes(H):
    # For any j the restriction has rank 5+j-s; colon is a quotient
    # of R/J. Only test the actual (T_j) degree-four split here.
    flags=[]
    for j,h in enumerate(H,1):
        b=reflect(h); possible=[]
        for s in range(j+2):
            c3=b[3]-(15-s)
            if not 0<=c3<=V[3]: continue
            P=ci(5,ht(5,s))
            if any(step(P,2,15-s,d) and step(V,3,c3,b[4]-d)
                   for d in range(b[3]+1)): possible.append(s)
        flags.append(possible)
    return flags
for c in (2,3,4,5):
    H=alt(c)
    print("terminal shadow",H[-1][6],"flag/link checks",audit(H),
          "possible s_j through degree four",j4passes(H))

def caps(h=(1,5,15)):
    i=len(h)
    if i==8:
        if sum(h)==125 and h[7]<=11: yield h+(0,0,0)
        return
    lo=max(7 if i==7 else 0,125-sum(h)-sum(U[i+1:8]))
    for y in range(lo,min(U[i],125-sum(h))+1):
        if step(U,i-1,h[-1],y): yield from caps(h+(y,))
A=list(caps())
H=alt(4)[-1]
for link in (False,True):
    bound={i:max4(i,link)[0] for i in range(19,24)}
    B=[a for a in A if reflect(a)[4]<=bound[reflect(a)[3]]]
    L=[a for a in B if a[5]>=15]
    print("Point degree-four split link",link,"caps",len(B),
          "necessary low-flag support",len(L),
          "failing alternative template",
          Counter(tuple(i for i,(x,y) in enumerate(zip(H,a)) if x>y)
                  for a in L if not all(x<=y for x,y in zip(H,a))))
```
