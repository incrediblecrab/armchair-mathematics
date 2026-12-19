```python
from itertools import combinations as cb, permutations
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import factorial
from time import monotonic

# Verify the gap-one identity and the precise gap-two objective used in
# the 407 SAT boxes as polynomial identities, not numerical probes.
E=255
def sub(x,y): return x&y==x
def mask(xs): return sum(1<<(i-1) for i in xs)
def lab(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
fano={mask((i,j,i^j)) for i,j in cb(range(1,8),2)}
rk=[s.bit_count()-3+(2 if (E^s) in fano else min(3,(E^s).bit_count())) for s in range(256)]
cl=[s|sum(1<<j for j in range(8) if not s>>j&1 and rk[s|1<<j]==rk[s]) for s in range(256)]
F=[s for s in range(256) if cl[s]==s]
L,R,H=([s for s in F if rk[s]==k] for k in (2,3,4))
rh={r:[h for h in H if sub(r,h)] for r in R}
lr={l:[r for r in R if sub(l,r)] for l in L}
lh={l:[h for h in H if sub(l,h)] for l in L}

# A monomial's integer key stores its exponent vector in base 8. No
# degree ever exceeds four. Coefficients are integers or Fractions.
class P(dict):
    def __init__(self,x=0):
        super().__init__(x if isinstance(x,dict) else ({0:x} if x else {}))
    def __add__(self,o):
        out=P(self)
        for k,v in (o if isinstance(o,P) else P(o)).items():
            out[k]=out.get(k,0)+v
            if not out[k]: del out[k]
        return out
    __radd__=__add__
    def __neg__(self): return self*(-1)
    def __sub__(self,o): return self+(-o)
    def __rsub__(self,o): return -self+o
    def __mul__(self,o):
        if not isinstance(o,P): return P({k:o*v for k,v in self.items()}) if o else P()
        out={}
        for k,v in self.items():
            for j,u in o.items():
                a=k+j; out[a]=out.get(a,0)+v*u
        return P({a:v for a,v in out.items() if v})
    __rmul__=__mul__
    def __pow__(self,n):
        out=P(1)
        for _ in range(n): out=out*self
        return out
def var(i): return P({1<<(3*i):1})
def C(t,k):
    p=P(1)
    for j in range(k): p=p*(t-j)
    return p*Fraction(1,factorial(k))
def factors(m):
    while m:
        i=((m&-m).bit_length()-1)//3
        k=(m>>(3*i))&7
        yield i,k
        m-=k<<(3*i)
def square_sum(A,B,d):
    # sum_{t=2}^d (t-1) C(A+Bt,2), polynomially.
    return (C(A,2)*C(d,2) + B*(2*A-1)*C(d+1,3)
            + B*B*(3*C(d+1,4)+2*C(d+1,3)))
def full(z):
    V=4096-sum(z[h]**4 for h in H)
    Q=P(35)-sum(C(z[h],4) for h in H)
    for r in R:
        c=z[r]; x=8-sum(z[h] for h in rh[r]); y=len(rh[r])-1
        V-=4*x*c**3+3*y*c**4
        Q+=(1-x-y*c)*C(c,3)+y*C(c,4)
    for l in L:
        d=z[l]; x=8-sum(z[r] for r in lr[l]); y=len(lr[l])-1
        def vterm(x,y): return 6*x*x*d*d+8*x*y*d**3+3*y*y*d**4
        V-=vterm(x,y); Q-=square_sum(x-1,y,d)
        for h in lh[l]:
            ss=[r for r in lr[l] if sub(r,h)]
            u=z[h]-sum(z[r] for r in ss); v=len(ss)-1
            V+=vterm(u,v); Q+=square_sum(u,v,d)
    return V,Q
V,Q=full({s:var(s) for s in L+R+H})
for m in set(Q)|set(V):
    fs=[s for s,k in factors(m)]
    assert sum(k for s,k in factors(m))<=4
    assert all(sub(a,b) or sub(b,a) for a,b in cb(fs,2))
print("ordinary polynomial nonzero monomials (V,Q):",len(V),len(Q),flush=True)

grp=[]
for u,v,w in permutations(range(1,8),3):
    if w==u^v: continue
    p=[(u if i&1 else 0)^(v if i&2 else 0)^(w if i&4 else 0) for i in range(1,8)]+[8]
    grp.append([mask(p[j] for j in range(8) if s>>j&1) for s in range(256)])
unmarked=set(H); ts=[]
while unmarked:
    T=min(unmarked); orb={g[T] for g in grp}
    unmarked-=orb; ts.append((T,len(orb)))

@lru_cache(None)
def reducekey(m):
    ordinary=0; events=[]
    for i,k in factors(m):
        if i<256: ordinary+=k<<(3*i)
        else: events.append((i%256,i//256))
    for s,k in events:
        # Saturation at a smaller exterior flat implies the same or lower
        # threshold on every larger exterior flat.
        if not any((x,h)!=(s,k) and sub(x,s) and h>=k for x,h in events):
            ordinary+=1<<(3*(256*k+s))
    return ordinary

def projected(T,w):
    out=P(20)
    for r in R:
        if sub(r,T): out-=C(w[r],3)
    for l in L:
        if not sub(l,T): continue
        rr=[r for r in lr[l] if sub(r,T)]
        out+=(sum(w[r] for r in rr)-6)*C(w[l],2)-2*(len(rr)-1)*C(w[l]+1,3)
    for s in L+R+H:
        I=s&T
        if I==s or rk[s]!=max(1,rk[I])+1: continue
        delta=var(512+s)
        if rk[s]==4:
            cost=-C(w[I],2)+sum(C(w[l],2) for l in L if sub(l,I))
        elif rk[s]==3:
            rr=[r for r in lr[I] if sub(r,T)]
            cost=w[I]*(sum(w[r] for r in rr)-5-(len(rr)-1)*w[I])
        else:
            cost=P(-10)+sum(C(w[h&T],2) for h in lh[s])
            for r in lr[s]:
                u=w[r&T]
                cost+=5*u+(len(rh[r])-1)*C(u+1,2)-u*sum(w[h&T] for h in rh[r])
        out+=delta*cost
    return out

start=monotonic()
for T,nT in ts:
    for gap in (0,1,2):
        w={s:(P(8-gap) if s==T else var(s) if rk[s]>=2 else P()) for s in F if sub(s,T)}
        zz={}
        for s in L+R+H:
            p=w[s&T]
            if not sub(s,T):
                for k in range(1,gap+1): p=p+var(256*k+s)
            zz[s]=p
        @lru_cache(None)
        def expmon(m):
            if not m: return P(1)
            i=next(factors(m))[0]
            return zz[i]*expmon(m-(1<<(3*i)))
        expr=V if gap==0 else Q
        expected=projected(T,w) if gap==2 else P()
        rem=Counter()
        for m,v in expr.items():
            for j,c in expmon(m).items(): rem[reducekey(j)]+=v*c
        for j,c in expected.items(): rem[reducekey(j)]-=c
        bad=[(tuple(factors(j)),v) for j,v in rem.items() if v]
        print("T",lab(T),"orbit",nT,"gap",gap,"quantity","V" if gap==0 else "Q",
              "expected monomials",len(expected),"residual nonzero",len(bad),flush=True)
        assert not bad,bad[:3]
        expmon.cache_clear()
print("covered hyperplanes",sum(n for T,n in ts),"elapsed",round(monotonic()-start,1))
```
