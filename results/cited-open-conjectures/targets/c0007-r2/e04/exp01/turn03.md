```python
from itertools import combinations as C, combinations_with_replacement as CW, permutations
from functools import cache
from collections import Counter
from math import comb

profiles=[(4,4,4,4),(4,4,4,3),(4,4,4,2),(4,4,3,3)]
maps=[[sum(1<<p[i] for i in range(4) if m>>i&1) for m in range(16)]
      for p in permutations(range(4))]
def templates():
    for s in profiles:
        singles=tuple(1<<i for i in range(4) for _ in range(s[i]))
        seen=set()
        for d in CW([m for m in range(1,16) if m.bit_count()>1],21-sum(s)):
            if all(s[i]+sum(m>>i&1 for m in d)==7 for i in range(4)):
                seen.add(min(tuple(sorted(mp[m] for m in singles+d)) for mp in maps))
        yield from sorted(seen)

@cache
def parts(n,lo=1):
    if n==0:
        return [()]
    return [(v,)+p for v in range(lo,n+1) for p in parts(n-v,v)]
def alpha_lb(n):
    return 1+(n>=3)+(n>=6)+(n>=9) if n else 0
@cache
def matching(n):
    # Tutte--Berge: components of G-S are mutually red-anticomplete.
    # A triangle-free component on >=3,6,9 vertices has alpha >=2,3,4.
    deficiency=max(sum(k%2 for k in P)-s for s in range(n+1)
                   for P in parts(n-s) if sum(map(alpha_lb,P))<=5)
    return (n-deficiency)//2

def local(t,k):
    rs=[i for i in range(4) if k>>i&1]
    s={i:t.count(1<<i) for i in rs}
    n=2+sum(m&k==m for m in t)
    # This side is the common red neighbourhood of the two opposite roots.
    # Each red degree is <=5; the two root red degrees sum to 2+sum(s).
    redmax=min(n*n//4,(5*(n-2)+2+sum(s.values()))//2,29 if n==12 else 100)
    return n,comb(n,2)-redmax,rs,s

def options(t,k,z,b):
    X,Y=local(t,k),local(t,15^k)
    nx,mx,rx,sx=X
    ny,my,ry,sy=Y
    Z=[m for m in t if m&k and m&(15^k)]
    q=len(Z)
    assert nx+ny+q==25 and z in Z
    D=2*b-175
    fx=(z&k).bit_count()
    fy=(z&(15^k)).bit_count()
    def side(n,roots,s,mask,bl,forced,tau_other,nu,delta_cap):
        cap=13-n  # internal blue degree >= n-6, total degree = 7+delta
        # If z is red to root u, each red neighbour of u also red to z
        # must itself cover the red edges on the opposite red-neighbour set:
        # u has no blue edge at all across X,Y.
        nforced=0
        if forced==1:
            i=next(i for i in roots if mask>>i&1)
            nforced=max(0,s[i]-(bl-forced))
        delta=max(nu*max(0,tau_other-2*cap),
                  nforced*max(0,tau_other-cap))
        needed=max(nu,nforced)*tau_other
        return needed,delta
    good=[]
    for dz in range(D+1):
        for c in range(q):
            # c blue edges from z to Z-z.
            sumxy=7+dz-c
            maxzz=comb(q-1,2)+c
            crossmax=b-mx-my-7*q-dz+maxzz
            for ax in range(fx,nx-2+fx+1):
                ay=sumxy-ax
                if not fy<=ay<=ny-2+fy:
                    continue
                u,v=nx-ax,ny-ay
                nu,nv=matching(u),matching(v)
                tu,tv=max(nu,u-5),max(nv,v-5)
                ex,dx=side(nx,rx,sx,z,ax,fx,tv,nu,D)
                ey,dy=side(ny,ry,sy,z,ay,fy,tu,nv,D)
                crossmin=max(ex,ey)
                if crossmin<=crossmax and dx+dy+dz<=D:
                    good.append((dz,c,ax,ay,crossmin,dx,dy))
    return good

def joint(t,k,b):
    nx,mx,_,_=local(t,k)
    ny,my,_,_=local(t,15^k)
    Z=[z for z in t if z&k and z&(15^k)]
    q=len(Z)
    D=2*b-175
    opts={z:options(t,k,z,b) for z in set(Z)}
    if any(not opts[z] for z in Z):
        return False
    # Account simultaneously for all attachments into X and Y, their common
    # cross-edge budget, and the *same* five or fewer degree-deficit units.
    # Degrees c inside Z are relaxed to their sum, not assumed independent edges.
    @cache
    def dfs(j,d,c,ax,ay,lo,dx,dy):
        if d+dx+dy>D:
            return False
        if j==q:
            if c%2:
                return False
            hi=b-mx-my-7*q-d+c//2
            for cross in range(lo,hi+1):
                for DX in range(dx,D-d-dy+1):
                    DY=D-d-DX
                    xx=7*nx+DX-cross-ax
                    yy=7*ny+DY-cross-ay
                    if xx%2==yy%2==0 and 2*mx<=xx<=2*(4*nx-10) and 2*my<=yy<=2*(4*ny-10):
                        return True
            return False
        for e,f,a,h,l,x,y in opts[Z[j]]:
            if dfs(j+1,d+e,c+f,ax+a,ay+h,max(lo,l),max(dx,x),max(dy,y)):
                return True
        return False
    return dfs(0,0,0,0,0,0,0,0)

print("minimum matching lower bounds for m=0..12:",[matching(i) for i in range(13)])
counts=Counter()
for i,t in enumerate(templates()):
    pivots=[3,5,9]
    if any(max(local(t,k)[0],local(t,15^k)[0])>12 for k in pivots):
        print(i,"impossible: common-red size >12",flush=True)
        continue
    surviving=[]
    for b in (88,89,90):
        failures=[(k,local(t,k)[0],local(t,15^k)[0]) for k in pivots if not joint(t,k,b)]
        if failures:
            print(i,300-b,"red: excluded by (root mask, side sizes)",failures,flush=True)
        else:
            surviving.append(300-b)
        counts[300-b,bool(failures)]+=1
    print(i,"remaining red counts",surviving,flush=True)
print("totals (red edges, excluded by matching/degree test):",dict(counts))
```
