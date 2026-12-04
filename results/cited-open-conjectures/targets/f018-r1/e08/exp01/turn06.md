```python
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import comb
from collections import defaultdict

@lru_cache(maxsize=60000)
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

# Exact extraction near two faces, without a loop of length A,D,E,F or r.
# q = number of F copies not choosing st; v = number of ut choices;
# j = l-v; w = number of E/F copies choosing neither t nor st.
def coeff(A,D,E,F,r,i,k,l,m,h):
    N,G,n = D+E,E+F,A+r
    cap = N+F-m
    kc,hc = cap-k,G+l-h
    if min(r,i,k,l,m,h,kc,hc)<0:
        return 0
    ans = 0
    for j in range(max(0,l-n),min(l,hc)+1):
        v,w = l-j,hc-j
        amark = sum(C(A,i-d)*C(w,d)*C(n-i+d,v)
                    for d in range(max(0,i-A),min(w,i)+1))
        if not amark:
            continue
        for q in range(max(0,F-m),min(F,kc)+1):
            pre = amark*C(F,q)*C(cap-q,k)
            for b in range(max(0,j-n+v),min(D,j)+1):
                # b of the j unpaired u's are supplied by marked D copies.
                ub = pre*C(n-v,j-b)*C(D,b)
                for wf in range(max(0,w-E),min(q,w)+1):
                    we = w-wf
                    ans += ub*C(q,wf)*C(E,we)*C(N-b-we,m-F+q-b)
    return ans

def direct(case,r):
    W = {(0,)*5:1}
    polys = (("", "a", "u", "au", "ut"),("", "c", "s", "su"),
             ("", "a", "t", "c", "ca", "ct", "st"),("", "a", "t", "st"),
             ("", "u", "ut"))
    for words,p in zip(polys,(*case,r)):
        shifts = [tuple(w.count(v) for v in "acust") for w in words]
        for _ in range(p):
            V = defaultdict(int)
            for load,val in W.items():
                for step in shifts:
                    V[tuple(a+b for a,b in zip(load,step))] += val
            W=V
    return W

checks=0
for case,r in [((2,2,3,1),2),((1,3,1,3),3),((2,1,2,3),4),((0,3,2,2),1)]:
    A,D,E,F=case
    tab=direct(case,r)
    for load in product(range(A+E+F+1),range(D+E+1),range(A+r+D+1),
                        range(D+E+F+1),range(A+r+E+F+1)):
        assert coeff(*case,r,*load)==tab.get(load,0),(case,r,load)
        checks+=1
print("independent coefficient checks",checks,flush=True)

def latent(J,r,k,l,m,h,g,f,nu):
    # Specialize previous latent weights to A=i=0, pi=nu.
    D,E,F=3*J,J,J
    v=r-nu
    return (C(D,g)*C(F,f)*C(E,m-g-f)*C(D+E-m+f,k)
            *C(r,v)*C(r+g-v,l-v)*C(E+F-m+g,h-m+g-v))

for J in (2,3,4,8,16,64,256):
    rc,k,l,m,h=J+1,2*J-1,J+1,3*J,3*J
    load=(0,k,l,m,h)
    paths = [(J+2,J-1,0),(J+1,J-1,0),(J+1,J,1),(J,J,1)]
    vals=[latent(J,rc+d,k+d,l,m,h+d,*pt)
          for d,pt in zip((-1,0,0,1),paths)]
    pairratio=Fraction((rc+1)*vals[1]*vals[2],rc*vals[0]*vals[3])
    assert pairratio==Fraction(J+2,2*(J+1))*Fraction(2*J,2*J-1)**2
    L,M,R=[coeff(0,3*J,J,J,rc+d,0,k+d,l,m,h+d) for d in (-1,0,1)]
    print("J",J,"latent midpoint ratio",pairratio,"summed ratio",
          Fraction((rc+1)*M*M,rc*L*R),
          "K triple" if J==3 else "",(L,M,R) if J==3 else "",flush=True)

# Look for a joined violation rather than mistaking a bad latent pair for one.
# Unequal powers; all three signs of m-(D+E) or m-(E+F) are allowed.
for J in (4,8,16,32,64,128,256):
    tested=rawloss=0
    best=None
    for A,D,E,F,m in [(0,3*J,J,J,3*J),(J,3*J,J,J,3*J),
                       (2*J,J,2*J,3*J,4*J),(J,2*J,J,2*J,4*J),
                       (J,3*J,2*J,2*J,4*J),(3*J,2*J,J,3*J,3*J)]:
        cap=D+E+F-m
        for r,l in ((J+1,J+1),(3*J,2*J),(8*J,J+1)):
            for i,kdef,hdef in product(sorted({0,1,A//2,A,A+1}), range(1,5),range(1,5)):
                k,h=cap-kdef,E+F+l-hdef
                L,M,R=[coeff(A,D,E,F,r+d,i,k+d,l,m,h+d) for d in (-1,0,1)]
                if not L*R:
                    continue
                tested+=1
                rawloss+=M*M<L*R
                num,den=(r+1)*M*M,r*L*R
                if best is None or num*best[1]<best[0]*den:
                    best=(num,den,(A,D,E,F),r,(i,k,l,m,h),(L,M,R))
                if num<den:
                    j=num//(den-num)+1
                    print("HIT (A,D,E,F), r, load, K triple, j, B",
                          (A,D,E,F),r,(i,k,l,m,h),(L,M,R),j,r+j,flush=True)
                    raise SystemExit
    ratio=Fraction(best[0],best[1])
    print("J",J,"joins,raw losses",tested,rawloss,"min ratio",ratio,
          "at (A,D,E,F),r,load",best[2:5],flush=True)
```
