```python
from fractions import Fraction as Q
from math import comb, gcd
from functools import reduce
from itertools import combinations
from collections import Counter
import sympy as sp

# Exact continuum tests of the rational center, without eigenvalue sampling.
# x_0,...,x_3 are successive differences of the four sorted part sizes;
# zero parts are allowed. d is a common cross-edge retention probability.
c = [-31270731,8083780,4594651,-1422483]
L = 10**8
y = sp.Symbol("y")
h = sp.Rational(1,16)+(y-3)*sum(sp.Rational(a,L)*y**j for j,a in enumerate(c))
p = sp.Poly(y**2*(1+y)**2*h,y)
P = [int(L*p.nth(k)) for k in range(9)]
assert all(sp.Rational(P[k],L)==p.nth(k) for k in range(9))
print("L p coefficients from degree 2 to 8:",P[2:])

# Exact Bernstein interval test, also used to test a trace certificate
# for all finite bipartite graphs, a subclass with arbitrarily many cells.
def interval(poly,a,b):
    f = sp.Poly(poly,y); m=f.degree()
    coef=[f.nth(k) for k in range(m+1)]
    for lev in range(12):
        mins=[]
        for t in range(2**lev):
            x=sp.Rational(a)+(b-a)*sp.Rational(t,2**lev)
            u=sp.Rational(b-a,2**lev)
            power=[u**i*sum(coef[k]*comb(k,i)*x**(k-i) for k in range(i,m+1))
                   for i in range(m+1)]
            mins.append(min(sum(power[i]*sp.Rational(comb(j,i),comb(m,i))
                                for i in range(j+1)) for j in range(m+1)))
        if min(mins)>=0:return lev,min(mins)
    return None
print("h on [-2,0]",interval(h,-2,0))
print("((1+y)^2 h-1)/(3-y) on [0,3]",interval(sp.cancel(((1+y)**2*h-1)/(3-y)),0,3))
# u = squared positive scaled singular value, 0<=u<=4.
bb=sp.Rational(9,4)-2*sum(sp.Rational(P[2+2*j],L)*y**j for j in range(4))
print("bipartite margin per squared singular value:",interval(bb,0,4))
print("bipartite critical positions:",sp.solve(sp.diff(bb,y),y))

# Sparse integer polynomials in the four size differences.
zero=(0,)*4
one={zero:1}
def add(*terms):
    out=Counter()
    for s,a in terms:
        for i,k in a.items():out[i]+=s*k
    return {i:k for i,k in out.items() if k}
def mul(a,b):
    out=Counter()
    for i,k in a.items():
        for j,t in b.items():out[tuple(u+v for u,v in zip(i,j))]+=k*t
    return dict(out)
def product(seq):
    return reduce(mul,seq,one)
def variable(i):
    return {tuple(int(j==i) for j in range(4)):1}
parts=[add(*[(1,variable(i)) for i in range(j+1)]) for j in range(4)]
n=add(*[(1,t) for t in parts])
npow=[one]
for k in range(8):npow.append(mul(npow[-1],n))
q=[one]+[add(*[(1-k,product(s)) for s in combinations(parts,k)]) for k in range(1,5)]
M=[{zero:4}]
for k in range(1,9):
    terms=[(-1,mul(q[j],M[k-j])) for j in range(1,min(4,k-1)+1)]
    if k<=4:terms.append((-k,q[k]))
    M.append(add(*terms))
A=[{} if k<2 else mul(M[k],npow[8-k]) for k in range(9)]
mon=sorted(npow[8])
assert len(mon)==165
# For k>=3 the step graphon's kth cycle moment is d^k tr(Q^k).
# For k=2 the multiplier is d, not d^2. The same formula at d=1
# gives the exact normalized trace of every finite complete multipartite graph.
def slack_polys():
    out=[]
    for a in mon:
        f=[0]*9
        f[0]=9*L*npow[8][a]
        for k in range(2,9):
            f[1 if k==2 else k]-=4**k*P[k]*A[k].get(a,0)
        out.append(f)
    return out
fs=slack_polys()
v=[sum(f) for f in fs]
print("complete multipartite d=1: negative/zero/positive coefficients",
      sum(a<0 for a in v),sum(a==0 for a in v),sum(a>0 for a in v))
print("negative monomials:",[(m,a) for m,a in zip(mon,v) if a<0][:15])
print("zero monomials:",[m for m,a in zip(mon,v) if a==0])
# Each coefficient in the size variables is an integer polynomial of d.
# Test all 165 simultaneously by exact de Casteljau subdivisions.
B=[[sum(Q(f[k]*comb(j,k),comb(8,k)) for k in range(j+1)) for j in range(9)] for f in fs]
def half(a):
    rows=[a]
    while len(rows[-1])>1:
        s=rows[-1];rows.append([(x+y)/2 for x,y in zip(s,s[1:])])
    return [s[0] for s in rows],[s[-1] for s in rows[::-1]]
def prove(B,dep=0):
    global worstdepth,leafcount
    if all(min(b)>=0 for b in B):
        worstdepth=max(worstdepth,dep);leafcount+=1
        return True
    if dep==10:return False
    a,b=zip(*(half(x) for x in B))
    return prove(a,dep+1) and prove(b,dep+1)
worstdepth=leafcount=0
ok=prove(B)
print("common thinning: size coefficients sufficient?",ok,"max depth",worstdepth,"leaves",leafcount)
if not ok:
    bad=[]
    for m,f in zip(mon,fs):
        vals=[sum(Q(u)*Q(t,64)**k for k,u in enumerate(f)) for t in range(65)]
        if min(vals)<0:bad.append((m,vals.index(min(vals)),float(min(vals)/(L*npow[8][m]))))
    print("negative coefficient samples:",sorted(bad,key=lambda x:x[2])[:18])
    # Partition projective size space into the 24 cones defined by the
    # ordering of its four differences. On each cone all differences
    # are sums of nonnegative increments, so this is a positive basis change.
    from itertools import permutations
    import numpy as np
    # Integer multinomial transform in the 165-dimensional homogeneous basis.
    tr=[]
    for m in mon:
        f=product(parts[j] for j in range(4) for _ in range(m[j]))
        tr.append([f.get(a,0) for a in mon])
    tr=np.array(tr,dtype=object).T
    ix={m:i for i,m in enumerate(mon)}
    def cone(F,order):
        idx=[ix[tuple(m[order[j]] for j in range(4))] for m in mon]
        return tr@F[idx,:]
    G=np.array(fs,dtype=object)
    def testcone(G):
        # Integral Bernstein coefficients in units of 1/280.
        den=280
        U=np.array([[den*comb(j,k)//comb(8,k) if j>=k else 0
                     for j in range(9)] for k in range(9)],dtype=object)
        B=G@U
        def rec(B,dep):
            if (B>=0).all():return True
            if dep==7:return False
            t=B;a=[t[:,0]*256];b=[t[:,-1]*256]
            for j in range(1,9):
                t=t[:,:-1]+t[:,1:]
                a.append(t[:,0]*(1<<(8-j)));b.append(t[:,-1]*(1<<(8-j)))
            return rec(np.stack(a,1),dep+1) and rec(np.stack(b[::-1],1),dep+1)
        return rec(B,0)
    fail=[]
    for order in permutations(range(4)):
        if not testcone(cone(G,order)):fail.append(order)
    print("after one exact cone subdivision: failures",fail,flush=True)
    if 0<len(fail)<=10:
        for order in fail:
            GG=cone(G,order)
            ff=[r for r in permutations(range(4)) if not testcone(cone(GG,r))]
            print("second subdivision",order,"failures",ff,flush=True)
```
