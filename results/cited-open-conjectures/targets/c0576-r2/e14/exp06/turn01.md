```python
from itertools import combinations
from math import comb
from collections import defaultdict
import sympy as sp

# Coordinate i is bit i-1. A flat is a mask whose bit x denotes vector x.
pts = [x for x in range(1, 64) if x.bit_count() % 2 == 0]
def mask(xs):
    return sum(1 << x for x in xs)
def elements(F):
    while F:
        t = F & -F
        yield t.bit_length()-1
        F -= t
E = mask(pts)
levels = [[0]]
for k in range(5):
    nxt = set()
    for F in levels[-1]:
        xs = list(elements(F))
        for p in pts:
            if not (F >> p) & 1:
                nxt.add(F | (1 << p) | mask(p ^ x for x in xs))
    levels.append(sorted(nxt))
assert list(map(len,levels)) == [1,31,155,155,31,1]
flats = sum(levels, [])
def sub(F,G): return F & G == F
up = {(F,k):[G for G in levels[k] if sub(F,G)]
      for i in range(5) for F in levels[i] for k in range(i+1,6)}
H = [mask(x for x in pts if not (x >> i) & 1) for i in range(6)]
R = {(i,j):H[i]&H[j] for i,j in combinations(range(6),2)}
b = dict.fromkeys(flats,0)
b[E] = 3
for h in H: b[h] = 2
for (i,j),r in R.items():
    b[r] = b[mask(x for x in pts if ((x>>i)^(x>>j)) & 1 == 0)] = 1

def C(n,k):
    if n < 0: return (-1)**k * comb(k-1-n,k)
    return comb(n,k) if n>=k else 0

# Euler via the rank-4, rank-3, rank-2 blowups of P^4, in that order.
# For center F the j-th exceptional layer has fiber Euler
# (-1)^(rk(F)-1)*C(j-1,rk(F)-1); its base twist is j*(alpha-sum x_G).
def euler(z):
    a=z[E]
    q=C(4-a,4)-sum(C(z[h],4) for h in levels[4])
    for p in levels[3]:
        t=z[p]
        q += C(t,3)*(1-a+sum(z[h] for h in up[p,4]))-6*C(t+1,4)
    for l in levels[2]:
        t=z[l]
        if not t: continue
        assert t>=0
        pl=up[l,3]
        A=-a+sum(z[p] for p in pl)
        Bs=[z[h]-sum(z[p] for p in pl if sub(p,h)) for h in up[l,4]]
        # Base of this center is the blowup of P^2 at seven Fano points.
        for j in range(2,t+1):
            q -= (j-1)*(C(A-6*j+2,2)-sum(C(B+2*j,2) for B in Bs))
    return q

def VQ(z):
    vals=[euler({F:k*t for F,t in z.items()}) for k in range(5)]
    return sum((-1)**k*comb(4,k)*q for k,q in enumerate(vals)),vals[1]

assert VQ({F:2*t for F,t in b.items()}) == (0,-1)
gap2=[(F,G,[P for P in up[F,i+1] if sub(P,G)])
      for i in range(4) for F in levels[i] for G in up[F,i+2]]
def slack(z,cut):
    F,G,mid=cut
    return z[G]+2*z[F]-sum(z[P] for P in mid)
bs=[slack(b,cut) for cut in gap2]
assert min(bs)>=0

X=sp.Symbol('x')
def cubic(samples):
    a,v,w,y=samples
    ds=[a,v-a,w-2*v+a,y-3*w+3*v-a]
    return ds,sp.Poly(sum(t*sp.prod(X-i for i in range(k))/sp.factorial(k)
                          for k,t in enumerate(ds)),X)
def windows(V,Q,start):
    cuts={start}
    for P in [V,Q]:
        if P.degree()<=0: continue
        for (lo,hi),_ in P.intervals(eps=sp.Rational(1,8)):
            cuts.update(i for i in range(int(sp.floor(lo)),int(sp.floor(hi))+3)
                        if i>=start)
    cuts=sorted(cuts)
    out=[]
    for i,left in enumerate(cuts):
        right=cuts[i+1]-1 if i+1<len(cuts) else None
        if V.eval(left)>0 and Q.eval(left)<0:
            if out and out[-1][1]==left-1: out[-1]=(out[-1][0],right)
            else: out.append((left,right))
    return out

def test(label,step,c,start):
    vals=[VQ({F:n*step*b[F]+c[F] for F in flats}) for n in range(4)]
    vd,V=cubic([t[0] for t in vals])
    qd,Q=cubic([t[1] for t in vals])
    lower=start
    for cut,s in zip(gap2,bs):
        y=slack(c,cut)
        if y<0:
            if s==0:
                lower=None
                break
            lower=max(lower,(-y+step*s-1)//(step*s))
    W=windows(V,Q,start)
    print(label,"Vdiff",vd,"Qdiff",qd,"window",W,
          "gap2_min",lower,"survives",lower is not None and
          any(hi is None or hi>=max(lo,lower) for lo,hi in W))

# All transvections x -> x+ell(x)w modulo coordinate permutations.
# ell is a bitmask modulo complementation; ties of weight 3 are canonicalized.
reps={}
for w in pts:
    for s in range(1,63):
        if s.bit_count()>3 or (s&w).bit_count()%2: continue
        t=(s&w).bit_count()
        if s.bit_count()==3: t=min(t,w.bit_count()-t)
        reps.setdefault((w.bit_count(),s.bit_count(),t),(w,s))
reps[2,1,0]=(3,4)
for key in [(2,1,0)]+sorted(set(reps)-{(2,1,0)}):
    w,s=reps[key]
    g={x:x^(w if (x&s).bit_count()%2 else 0) for x in pts}
    c={F:min(b[F],b[mask(g[x] for x in elements(F))]) for F in flats}
    test(("transvection",key,w,s),1,c,0)

# U_S is the principal-filter height 1[S subseteq F], including F=E.
S=R[0,1]
for name,T in [("13",R[0,2]),("34",R[2,3])]:
    for u in range(1,4):
        for v in range(u,4):  # interchanging S,T is a coordinate permutation
            c={F:sum(max(0,(F&A).bit_count()-1)//2 for A in (S,T))
                 -u*sub(S,F)-v*sub(T,F) for F in flats}
            test(("offset",name,u,v),2,c,1)
```
