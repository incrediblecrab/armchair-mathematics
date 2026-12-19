```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

# Low-t chart, now for ALL m with h<=A+r+m. Even if m<G,
# division by (1+u)^(G-m) is legitimate before extracting u.
# The resulting binomial has nonnegative top A+r+m-h.
@cache
def Htab(D,E,F,T):
    H=[[0]*(T+1) for _ in range(T+1)]
    for x in range(min(D,T)+1):
        for y in range(max(0,T-x-E),min(F,T-x)+1):
            w=C(D,x)*C(F,y)*C(E,T-x-y)
            for k in range(T-y+1):
                for d in range(T-x+1):
                    H[k][d]+=w*C(T-y,k)*C(T-x,d)
    return H

# H obeys all three triangular-lattice rhombus inequalities:
# its degree-2T homogenization is
# (Z+X)^T (Z+Y)^T Z^T e_T(1/(Z+Y) [D], 1/Z [E], 1/(Z+X) [F]).
# For Im(X,Y,Z)>0 all arguments of e_T lie in the lower half-plane.
# For each pair of variables, differentiate to the lower corner,
# specialize the third variable to 1, and apply the Rayleigh inequality
# at zero. This gives the rhombus whose short diagonal joins the two
# singly incremented corners. Hence log H interpolates concavely on
# the unit triangles. For zeros use a positive linear epsilon-mixing
# of the three variables and pass to the limit.
def hive(D,E,F,T):
    H=Htab(D,E,F,T)
    def val(q):
        return H[q[0]][q[1]] if max(q[:2])<=T else 0
    rh=pairs=0
    for a in range(2*T+1):
        for b in range(2*T-a+1):
            w=(a,b,2*T-a-b)
            for t in range(3):
                if w[t]<2: continue
                i,j=(t+1)%3,(t+2)%3
                p=list(w); p[i]+=1; p[t]-=1
                q=list(w); q[j]+=1; q[t]-=1
                z=list(p); z[j]+=1; z[t]-=1
                assert val(p)*val(q)>=val(w)*val(z),(D,E,F,T,w,t)
                rh+=1
    for k in range(1,T):
        for x,L in enumerate(H[k-1]):
            for y,R in enumerate(H[k+1]):
                if L and R:
                    p=(x+y)//2
                    assert H[k][p]*H[k][x+y-p]>=L*R
                    pairs+=1
    return rh,pairs

def low(case,r,i,k,l,m,h):
    A,D,E,F=case
    G,n=E+F,A+r
    T=D+G-m
    ans={}
    for d,w in enumerate(Htab(D,E,F,T)[k]):
        v=w*C(A+d,i)*C(n+d-i,n+G-h-i)*C(n+m-h,l-h+G-d)
        if v:
            ans[d,]=v
    return ans

# High-t chart: a second cancellation removes even the r! normalization.
# Write U=1+u, L=1+a+t, X=(1+a)U+ut. Use UL=X+t to expand
# marked D slots, then (1+t)X=LP+at to expand the A+d copies of X.
# Extract in order u,a,t. The new latent coordinates are just (d,b).
def high(case,r,i,k,l,m,h):
    A,D,E,F=case
    N,G,n=D+E,E+F,A+r
    assert G>=m and G-m+l>=i
    out={}
    for d in range(min(D,m)+1):
        w=C(D,d)*C(N-d,k)*C(D+G-d-k,m-d)
        if not w: continue
        for b in range(min(A+d,i)+1):
            v=(w*C(A+d,b)*C(n+d-b,l)*C(A+G-m+d-b,i-b)
               *C(G-m+l-i,h-m+d-b))
            if v: out[d,b]=v
    return out

# A second exact expression for EACH high-chart summand. All four
# rising-factorial offsets are nonnegative, so all four factors are
# log-concave in the base argument. All remaining factors are fixed-index
# binomials or reciprocal factorials of affine translates of d,b,d-b.
from math import factorial
def verify_high(case,r,i,k,l,m,h,key,v):
    A,D,E,F=case
    N,G,n=D+E,E+F,A+r
    d,b=key
    top=factorial(D)*C(n+d-b,l)*C(G-m+l-i,h-m+d-b)
    den=1
    for base,offset in ((D-d,E),(N-d-k,F),(d,A),(A+d-b,G-m)):
        top*=factorial(base+offset)
        den*=factorial(base)
    for x in (k,m-d,D+G-k-m,b,i-b,A+G-m+d-i):
        den*=factorial(x)
    assert top==den*v

def sparse(case,r):
    polys=(("", "a", "u", "au", "ut"),("", "c", "s", "su"),
           ("", "a", "t", "c", "ca", "ct", "st"),("", "a", "t", "st"),
           ("", "u", "ut"))
    W={(0,)*5:1}
    for words,n in zip(polys,(*case,r)):
        shifts=[tuple(w.count(v) for v in "acust") for w in words]
        for _ in range(n):
            V=defaultdict(int)
            for x,w in W.items():
                for step in shifts:
                    V[tuple(i+j for i,j in zip(x,step))]+=w
            W=V
    return W

def test(case,stop):
    A,D,E,F=case
    G=E+F
    stats=Counter()
    for T in range(D+G+1):
        rh,pairs=hive(D,E,F,T)
        stats["rhombi"]+=rh
        stats["H midpoint pairs"]+=pairs
    tables=[]
    for rr in range(stop+2):
        W=sparse(case,rr)
        ts={}
        for load,val in W.items():
            i,k,l,m,h=load
            if h<=A+rr+m:
                tab=low(case,rr,*load)
                name="low"
            else:
                assert i+m<G
                tab=high(case,rr,*load)
                name="high"
                for key,v in tab.items():
                    verify_high(case,rr,*load,key,v)
            assert sum(tab.values())==val,(case,rr,load,name)
            stats[name+" coefficients"]+=1
            ts[load]=tab
        tables.append(ts)
        if rr<2: continue
        L,M,R=tables[-3:]
        r=rr-1
        for (i,k0,l,m,h0),left in L.items():
            k,h=k0+1,h0+1
            right=R.get((i,k+1,l,m,h+1))
            if not right: continue
            mid=M.get((i,k,l,m,h),{})
            name="low" if h<=A+r+m else "high"
            assert sum(mid.values())**2>=sum(left.values())*sum(right.values())
            stats[name+" joins"]+=1
            for x,v in left.items():
                for y,w in right.items():
                    lo=tuple((a+b)//2 for a,b in zip(x,y))
                    hi=tuple(a+b-q for a,b,q in zip(x,y,lo))
                    assert mid.get(lo,0)*mid.get(hi,0)>=v*w,(case,r,i,k,l,m,h,x,y)
                    stats[name+" raw midpoint pairs"]+=1
        del tables[:-2]
    print(case,dict(stats),flush=True)
    return stats

total=Counter()
for case in [(1,2,2,3),(2,4,3,4),(1,3,4,5),(2,5,1,5),(1,6,2,4),
             (3,1,2,0),(0,4,0,3),(1,0,3,2),(1,5,0,0)]:
    total.update(test(case,3))
print("Totals:",dict(total))
```
