```python
from functools import cache
from itertools import combinations
from math import comb, factorial
from fractions import Fraction
from time import monotonic

# Two-hub endpoints. The 71 unmarked vertices are joined to u and v
# and form either a clique or a coclique. The marked span carries an
# arbitrary finite rank-three point configuration N. The interface point
# e = e_u-e_v need NOT be present. Complete by e, then filter the flats
# that remain spanned after deleting it.
h = 71
r = h+3
W = 2000
X = 1 << W

@cache
def stir(n,k):
    if k<0 or k>n: return 0
    return 1 if n==0 else k*stir(n-1,k)+stir(n-1,k-1)

@cache
def ways(b,n,k,clique):
    if k<0 or k>n: return 0
    if not clique: return comb(n,k)*b**(n-k)
    if not n: return 1
    return (b+k)*ways(b,n-1,k,True)+ways(b,n-1,k-1,True)

def gamma(val):
    c=[]
    for i in range(r):
        a=val%X
        if a>X//2: a-=X
        c.append(a)
        val=(val-a)//X
    assert val==0 and c==c[::-1]
    g=[]
    for i in range((r-1)//2+1):
        g.append(c[i]-sum(a*comb(r-1-2*j,i-j) for j,a in enumerate(g)))
    return tuple(g)

def sign(g,p,q):
    a,b=g[-1],1
    for v in reversed(g[:-1]):
        b*=q
        a=b*v-p*a
    return (a>0)-(a<0)

def sep(gs):
    out=[Fraction(0)]; want=-1
    if min(g[0] for g in gs)<=0: return []
    for e in range(-130,21):
        for i in range(32,64):
            p,q=i<<max(0,e),32<<max(0,-e)
            if all(sign(g,p,q)==want for g in gs):
                out.append(Fraction(p,q)); want=-want
                if len(out)==len(gs[0]): return out
    return out

def test(clique, missing):
    # A local flat specifies the number b=1 or 2 of distinct hub blocks.
    # After removing e, the singleton {e} and the two-point lines {e,p}
    # require an outside vertex in the merged hub block, to supply e by
    # a path. No other local flat needs this condition.
    P=(1,2,False); E=(1,1,missing)
    avoid=(2,2,False); thick=(2,1,False); thin=(2,1,missing)
    @cache
    def allowed(chain):
        levels=((0,2,False),)+chain+((3,1,False),)
        U={}
        for i in reversed(range(len(levels))):
            ri,_,required=levels[i]
            for a in range(h+1):
                d=a+3-ri
                for occupied in (False,True):
                    if required and not occupied: continue
                    v=[0]*d
                    for j in range(i,len(levels)):
                        rj,bj,need=levels[j]
                        for k in range(a+int(j!=i)):
                            e0=k+3-rj
                            total=ways(bj,a,k,clique)
                            none=0 if occupied else (stir(a,k) if clique else int(a==k))
                            if none and not need:
                                v[e0]+=none*U[j,k,False]
                            if total!=none:
                                v[e0]+=(total-none)*U[j,k,True]
                    acc=sum((z<<(W*(d-j+1)))-z for j,z in enumerate(v) if z)
                    U[i,a,occupied]=(1<<(W*d))-acc//(X-1)
        return (-1)**r*U[0,h,False]
    base=allowed(())
    @cache
    def face(f): return allowed((f,))-base
    @cache
    def flag(p,l): return allowed((p,l))-base-face(p)-face(l)

    def seed(n,triples):
        lines=list(map(frozenset,triples))
        lines+= [frozenset(ab) for ab in combinations(range(n),2)
                 if not any(set(ab)<=t for t in lines)]
        V=base+face(E)+(n-1)*face(P)
        for t in lines:
            l=avoid if 0 not in t else (thin if len(t)==2 else thick)
            V+=face(l)+sum(flag(P if i else E,l) for i in t)
        return V

    # Starting with a basis of N: if e is present take it in the basis.
    # If e is absent, it is either on a side of the basis triangle or
    # on none. This exhausts the possible local seeds.
    seeds=[seed(4,[]),seed(4,[(0,1,2)])] if missing else [seed(3,[])]
    K22=gamma(seed(5,[(0,1,2),(0,3,4)]))
    if not clique: assert K22[0]==2**73-int(missing)

    # Inserting an ordinary point x changes exactly one line through e:
    # it is created thin, stays thick, or goes from thin to thick.
    special=[
        face(thin)+flag(E,thin)+flag(P,thin),
        flag(P,thick),
        face(thick)-face(thin)+flag(E,thick)-flag(E,thin)
        +2*flag(P,thick)-flag(P,thin)
    ]
    ordinary=[flag(P,avoid),face(avoid)+2*flag(P,avoid)]
    # At least one other line through x is necessary since N has rank 3.
    # Pair one such line with the new point and the special-line change.
    rays=list(dict.fromkeys(gamma(v) for v in
              seeds+ordinary+[face(P)+s+a for s in special for a in ordinary]))
    pts=sep(rays)
    print("outside",("clique" if clique else "independent"),"uv missing",missing,
          "rays",len(rays),"degree",len(rays[0])-1,
          "common negative gaps",len(pts)-1,"seed constants",[gamma(s)[0] for s in seeds],
          "K2,2 local base constant",K22[0],flush=True)
    if len(pts)==37:
        print("first/last separator t:",str(pts[1]),str(pts[-1]),flush=True)
        if missing and not clique:
            print("all separators for the missing-interface sparse case:",
                  [str(q) for q in pts],flush=True)
    else:
        print("ray constants",[g[0] for g in rays],
              "individual gaps",[len(sep([g]))-1 for g in rays],flush=True)

start=monotonic()
for clique in (False,True):
    for missing in (True,False):
        test(clique,missing)
print("seconds",round(monotonic()-start,1))
```
