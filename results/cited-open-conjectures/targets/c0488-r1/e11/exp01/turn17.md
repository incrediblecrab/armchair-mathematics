```python
from math import comb
from functools import cache
from itertools import product
from collections import Counter

@cache
def ci(v,q=0):
    p=[1]
    for k in (2,)*q+(3,)*(v-q):
        p=[sum(p[j-t] for t in range(k) if 0<=j-t<len(p)) for j in range(len(p)+k-1)]
    return tuple(p)

def at(h,i): return h[i] if 0<=i<len(h) else 0

@cache
def growth(x,i):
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
    if not (0<=x<=at(P,i) and 0<=y<=at(P,i+1)): return False
    return i>=len(P)-1 or (y<=growth(x,i) and P[i]-x<=growth(P[i+1]-y,len(P)-2-i))

U,V=ci(5),ci(4)
@cache
def fits(h,P):
    return min(h)>=0 and all(step(P,i,at(h,i),at(h,i+1)) for i in range(max(len(h),len(P))))
@cache
def ok(h):
    if h[0]!=1 or min(h)<0: return False
    v=at(h,1); z=at(h,2)
    if v>5 or z>comb(v+1,2): return False
    q=next(q for q in range(v+1) if z>=comb(v-q+1,2))
    return fits(h,ci(v,q))

def le(x,y): return all(a<=b for a,b in zip(x,y))
def plus(x,y): return tuple(a+b for a,b in zip(x,y))
def minus(x,y): return tuple(a-b for a,b in zip(x,y))
def ref(h): return tuple(x-at(h,10-i) for i,x in enumerate(U))

def caps(h=(1,5,15)):
    i=len(h)
    if i==8:
        if sum(h)==125 and h[7]<=11: yield h
        return
    lo=max(7 if i==7 else 0,125-sum(h)-sum(U[i+1:8]))
    for y in range(lo,min(U[i],125-sum(h))+1):
        if step(U,i-1,h[-1],y): yield from caps(h+(y,))
A=list(caps())

# General flags suffice: for a general j-plane of generators, adjoining
# one more generator contributes no more in each degree than it did
# one step earlier (quotienting the same cyclic module by a larger ideal).
# In a low flag the first principal row must have v=5 and g2=15
# by the mixed-CI link and degree-five increment argument of turn 8.
zero=(1,0,0,0,0,0,0,0)
inc=[]
for v in range(3):
    P=ci(v)
    for t in product(*(range(1+at(P,i)) for i in range(2,5))):
        z=(1,v)+t+(0,0,0)
        if ok(z): inc.append(z)

def flags(g):
    def rec(h,zold,path):
        if len(path)==7:
            yield path
            return
        for z in inc:
            if z[1]+h[6]>7 or not le(z,zold): continue
            if not ok(minus(g,z[::-1])) or not fits(minus(g,z[::-1]),U): continue
            n=plus(h,z[::-1])
            if ok(n) and fits(n,U):
                yield from rec(n,z,path+(n,))
    yield from rec(g,g,(g,))

F=[]
for y in range(15,31):
    g=(1,5,15,y,y,15,5,1)
    if fits(g,U) and ok(g):
        F.extend(flags(g))
print("Explicit numerical general-flag sieve (not an archival flag count):",
      len(F),"flags by terminal shadow",sorted(Counter(f[-1][6] for f in F).items()))
term={f[-1] for f in F}
small=[h for h in term if not any(k!=h and le(k,h) for k in term)]
print("Distinct low terminal rows, Pareto-minimal rows:",len(term),small)

# Test whether any specific low flag can be rescued just by increasing the
# pencil's shadow and carrying that increase along. Do not change any cap
# or presume the four-factor lemma for a rescued flag.
def check(H):
    g=H[0]; old=(0,)*8; zold=g
    for j,h in enumerate(H,1):
        z=minus(h,old)[::-1]
        if not (h[-1]==j and ok(h) and fits(h,U) and ok(z) and le(z,zold)): return False
        if j>1 and not (ok(minus(g,z[::-1])) and fits(minus(g,z[::-1]),U)): return False
        old=h; zold=z
    return True
def lift(f,m):
    inc=m-f[-1][6]
    return (f[0],)+tuple(h[:6]+(h[6]+inc,h[7]) for h in f[1:])
for m in (8,9,10):
    fail=[f for f in F if not check(lift(f,m))]
    print("Same-flag shadow lift to",m,"failure count",len(fail),
          "first failed pencil increment if any",minus(fail[0][1],fail[0][0])[::-1] if fail else None)

low=[a for a in A if any(le(h,a) for h in small)]
print("Caps supporting at least one tested low flag:",len(low))
for m in (8,9,10):
    # The floor flag tests preservation of cap support, separately from
    # preservation of the precise intermediate profile of every flag.
    g=(1,5,15,15,15,15,5,1)
    H=(g,)+tuple(g[:6]+(m,j) for j in range(2,8))
    assert check(H)
    e=[a for a in low if not le(H[-1],a)]
    print("No floor replacement of shadow",m,":",len(e),
          "exceptional (a6,a7) multiplicities",sorted(Counter((a[6],a[7]) for a in e).items()))
    print("Exceptional reflected (b3,b4) values:",sorted({ref(a)[3:5] for a in e}))
```
