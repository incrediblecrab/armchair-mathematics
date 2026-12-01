```python
from pathlib import Path
src = r'''
from cfh_probe_helper import *
from collections import Counter
from math import factorial
# Each hashable type describes a geometric lattice; lower() counts its lower intervals by type.
one=('B',0)
def boolean(r):return ('B',r)
def uni(r,n):return boolean(r) if n==r or r<=1 else ('U',r,n)
def pg(r,q):return boolean(r) if r<=1 else ('P',r,q)
def part(r):return boolean(r) if r<=1 else ('L',r)
def dow(r,m):return boolean(r) if r<=1 else ('D',r,m)
def times(*a):
    pieces=[]; b=0
    for v in a:
        for t in (v[2] if v[0]=='X' else (v,)):
            if t[0]=='B':b+=t[1]
            else:pieces.append(t)
    if b:pieces.append(boolean(b))
    if len(pieces)<2:return pieces[0] if pieces else one
    return ('X',sum(s[1] for s in pieces),tuple(sorted(pieces)))
def trunc(t,r):return t if r==t[1] else (boolean(r) if r<=1 else ('T',r,t))
def pencil(*a): # parallel connection of pointed projective, Boolean, or uniform matroids
    a=tuple(sorted(t for t in a if t[1]>1))
    if len(a)<=1:return a[0] if a else boolean(1)
    return ('J',1+sum(t[1]-1 for t in a),a)
def cone(u,t,q):
    if not u:return t
    if t[1]<=1:return pg(u+t[1],q)
    return ('C',u+t[1],u,t,q)
@lru_cache(None)
def profiles(n,lo=1):
    if not n:return ((),)
    return tuple((j,)+p for j in range(lo,n+1) for p in profiles(n-j,j))
def npart(n,p):
    return factorial(n)//prod(factorial(i) for i in p)//prod(factorial(v) for v in Counter(p).values())
@lru_cache(None)
def lower(t):
    k,r,*a=t
    if k=='B':return {boolean(i):comb(r,i) for i in range(r+1)}
    if k=='P':return {pg(i,a[0]):gauss(r,i,a[0]) for i in range(r+1)}
    if k=='U':return {**{boolean(i):comb(a[0],i) for i in range(r)},t:1}
    if k=='T':return {**{s:v for s,v in lower(a[0]).items() if s[1]<r},t:1}
    c=Counter()
    if k=='X':
        for row in product(*(lower(s).items() for s in a[0])):
            c[times(*(y[0] for y in row))]+=prod(y[1] for y in row)
    if k=='J':
        for join in (True,False):
            rows=[]
            for s in a[0]:
                ss=[]
                for v,m in lower(s).items():
                    N=s[2] if s[0]=='U' else gauss(s[1],1,s[2]) if s[0]=='P' else s[1]
                    n=v[2] if v[0]=='U' else gauss(v[1],1,v[2]) if v[0]=='P' else v[1]
                    through=m*n//N
                    ways=through if join else m-through
                    if ways:ss.append((v,ways))
                rows.append(ss)
            for row in product(*rows):
                c[(pencil if join else times)(*(y[0] for y in row))]+=prod(y[1] for y in row)
    if k=='C':
        u,h,q=a
        for j in range(u+1):
            for v,m in lower(h).items():
                c[cone(j,v,q)]+=gauss(u,j,q)*q**((u-j)*v[1])*m
    if k=='L':
        for p in profiles(r+1):
            c[times(*(part(j-1) for j in p))]+=npart(r+1,p)
    if k=='D':
        m=a[0]
        for z in range(r+1):
            for p in profiles(r-z):
                c[times(dow(z,m),*(part(j-1) for j in p))]+=comb(r,z)*npart(r-z,p)*m**(r-z-len(p))
    assert c[t]==1,(t,c)
    return dict(c)
@lru_cache(None)
def fg(t):
    if not t[1]:return (1,)
    return tuple(from_levels(lev(t),t[1],True))
@lru_cache(None)
def lev(t):
    a=[[0]*(j//2+1) for j in range(t[1])]
    for v,m in lower(t).items():
        if v==t:continue
        row=a[v[1]]
        for k,b in enumerate(fg(v)):row[k]+=m*b
    return a
def allg(t):
    a=lev(t)
    return [from_levels(a,j,False) for j in range(1,t[1]+1)]
'''
with open('cfh_types.py','x') as out:out.write(src)
exec(src)
from random import Random
rng=Random(8915)
near=(10**50,None);tested=0;bad=None
def visit(t):
    global near,tested,bad
    for d,g in enumerate(allg(t),1):
        if len(g)<3:continue
        tested+=1
        if len(g)==3 and g[0]*g[2]:
            ratio=g[1]**2/(4*g[0]*g[2])
            if ratio<near[0]:near=(ratio,(t,d,g))
        if complex_roots(g) and exactbad(g):bad=(t,d,g);return
for r in range(5,14):
    for m in [1,2,5,1000,10**8]:
        visit(dow(r,m))
for _ in range(550):
    n=rng.choice([2,2,3])
    pieces=[]
    for j in range(n):
        r=rng.randint(2,5)
        pieces.append(rng.choice([uni(r,rng.randrange(r,r+150)),pg(r,rng.choice([2,3,7,101,10009])),boolean(r)]))
    visit(pencil(*pieces))
    if bad:break
for _ in range(250):
    q=rng.choice([2,3,11,101]);u=rng.randint(1,4)
    t=times(*(rng.choice([pg(rng.randint(2,4),q),boolean(rng.randint(2,4)),uni(2,rng.randint(3,q+1))]) for j in range(2)))
    visit(cone(u,t,q))
    if bad:break
print("Truncated Dowling geometries, parallel connections and projective cones:",tested,"bad:",bad,"closest quadratic:",near)
```

