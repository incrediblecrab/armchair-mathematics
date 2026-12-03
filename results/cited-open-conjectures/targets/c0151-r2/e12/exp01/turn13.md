```python
from itertools import combinations, product
from fractions import Fraction as Q
from collections import Counter
import math
import sympy as sp

hs = """
1b5bdbbfbfd3f1 1b7acfbfb7d7f4 1bbdf3bfb7cff8 1bdadfbfafd7f0 1bdbf7e6ef73cc 1bfedfbfa7c7f0 1dbcbfe77fbbf0 1dfce75fdfeaf8 1f7cdfbfcfb3f0 1fbbeb9d7fabe8 1fd7dfafafd3f0 2bdbd7abff9bf0 357bf3bfafd7f8 3779d79fdfebf8 377bdfaf9f67d5 377bdfafafd3f0 3797dfa7bfdbf4 3dfe76dedf5ff0 3ed3dfbfafd3f0 3f995ebfbfdbf0 3fdb5ebfafd3f0 3fdbd7aa7d9ff0 5af6dfbfafd7f0 5af7f7e7afd73c 5b6ff37fafd7b8 5fc7bf3fafd3f0 66febb6f7fbbf0 66fff2eedfafb8 6fcf7eeedf63d1 72b7def6df4fd8 7677db7f77cbd8 767adeff6fd3f0 767bbb7f5fb3f0 767bbb7f779bf0 775b7afef71ff0 776b9fbfb7d3f0 777b1fbfb7d3f0 77b7addedf1ff0 7b8d76feffd3f0 7baf7e6f5fabf0 7baf7e775f9bf0 7cd57ef6ff9bf0 7ce7bf6f6fb3f0 7ce7bf776fb3e8 7cf67efe9f67f0 7cf67efee767cc 7cf73f776fb3e8 7d4d7ef6ffabe8 7d6e7efeaf57f0 7d6e7efeaf67e8 7d6f7eeed767d4
1bbdebdfb7cff8 1bbdf7d7dfdbf0 1bbdf7efd7e3f0 1bbdf7efe7e3f0 1bbeefd7dfdbf0 1bbefbcfefebb8 1bfed79fdfdbf0 1f79efdfd7e3f0 1f7cdfbf9fe3f0 1f7dcfdfd7e3f0 1fd7dfaf9fe3f0 357be7d7dfdbf8 377bdfaf57afd6 377bdfaf9fe3f0 3797df8fdfebf4 37b3efdfd7e3f0 3cd5dfcfefebf8 3cf7d79fdfdbf0 3cfabfcfefebb8 3cfe9f9fdfdbf0 3eb5dfbf9fe3f0 3fbd5ebf9fe3f0 5a7befd7dfdbf0 5a7bfbcfefebb8 5a7edfb7dfdbf0 5a7efb6fefebb8 5af6f3f7f7f33c 5af6f76fefebb8 5fc7bf3f9fe3f0 767abf7f5fe3f0 77587efeffe3f0 7763dfbfb7e3f0
""".split()
assert len(set(hs))==83
n=11; full=(1<<n)-1
verts=[[i for i in range(n) if s>>i&1] for s in range(full+1)]
pairs=list(combinations(range(n),2))
def decode(h):
    a=[0]*n
    for b,(i,j) in enumerate(pairs):
        if int(h,16)>>b&1:a[i]|=1<<j;a[j]|=1<<i
    return a

# Let eps=3/4-x'Ex for the ACTUAL subtemplate E. For a one-edge triple
# uv (edge), z (isolated), transfer mass along v=e_u+e_v-2e_z.
# On the segment [-min(x_u,x_v),x_z/2], the quadratic coefficient is 2.
# The barycentric average of the endpoint densities exceeds x'Ex by
# x_z min(x_u,x_v). Both endpoints obey Motzkin-Straus. Consequently if
# eps<=1/R^2, types with x_i>1/R induce a complete multipartite graph.
def required_R(a,s,parts):
    light=verts[full^s]
    choices=[[t for t,g in enumerate(parts) if not (a[i]&g)] for i in light]
    assert all(choices)
    winner=None
    for assignment in product(*choices):
        lab=dict(zip(light,assignment))
        bad=[(i,j) for i,j in combinations(light,2) if a[i]>>j&1 and lab[i]==lab[j]]
        if not bad:return 0
        # f,h count unordered weighted within-edges and missing cross-edges.
        # From delta=1-sum p_b²+2(f-h), the mass of core part b in
        # units 1/R is at least R/4 - sqrt(3(1+2*#bad)/4) - lightcount[b].
        count=[assignment.count(t) for t in range(4)]
        deg=Counter(v for ij in bad for v in ij)
        slots={}
        for i,j in bad:
            miss=[b for b,g in enumerate(parts) if b!=lab[i] and not (a[i]&a[j]&g)]
            assert miss
            slots[i,j]=min(miss,key=lambda b:count[b])
        # Each actual same-label edge ij can charge the two endpoints'
        # missing cross mass into its specified core part. The total load
        # per endpoint/core-part is at most the number of such light neighbors.
        load=Counter((i,b) for (u,v),b in slots.items() for i in (u,v))
        L=max(count[b]+5*max(load[u,b],load[v,b]) for (u,v),b in slots.items())
        rad=12*(1+2*len(bad))
        r=4*L+math.isqrt(rad)+(math.isqrt(rad)**2<rad)
        if winner is None or r<winner:winner=r
    return winner

# If the heavy core has <=3 parts, its density is at most
# (2/3)(1-l)^2+2l(1-l)+(3/4)l². In the strict clip x_i<1/4;
# for R>=32 there are >=4 heavy types, hence l<=7/R.
# The displayed bound increases on [0,7/R]. Work only in rationals.
def fewparts(R):
    l=Q(7,R)
    return Q(2,3)*(1-l)**2+2*l*(1-l)+Q(3,4)*l*l < Q(3,4)-Q(1,R*R)
triple_R=next(R for R in range(32,101) if fewparts(R))
hist=Counter();fourhist=Counter();ncores=0;worst=[]
for h in hs:
    a=decode(h)
    assert all(not all(a[i]>>j&1 for i,j in combinations(g,2))
               for g in combinations(range(n),5))
    maxR=0;num=0
    for s in range(1,full+1):
        if s.bit_count()<4:continue
        parts=sorted({s&~a[i] for i in verts[s]})
        if len(parts)!=4 or sum(b.bit_count() for b in parts)!=s.bit_count():continue
        # Since E<=A and all six cross joins of this four-part core exist,
        # A cannot have any additional within-core edge: it would make K5.
        r=required_R(a,s,parts)
        num+=1
        if r>maxR:maxR=r;arg=s
    ncores+=num;fourhist[maxR]+=1
    R=max(triple_R,maxR);hist[R]+=1
    worst.append((R,maxR,h,arg if maxR else 0))
R=max(hist)
print("exact high-density clipped certificate (all optional deletions):",
      "heavy supports with four parts",ncores,"<=3-part threshold R",triple_R,
      "four-part-only histogram",sorted(fourhist.items()),
      "combined R histogram",sorted(hist.items()))
print("all 83: delta >= ",Q(3,4)-Q(1,R*R)," and strictly clipped => F<=9/16;",
      "largest charging thresholds",sorted(worst,reverse=True)[:5])

# Exact stress family from the preceding turn. Find its BEST label
# certificate among core-compatible labels, with all optional joins allowed.
h="3eb5dfbf9fe3f0";a=decode(h)
b=[3,3,2,0,0,0,0,8,8,4,4];v=[0,0,0,1,1,1,1,-2,-2,0,0]
K=sp.symbols("k",integer=True,positive=True)
w=[K*p+t for p,t in zip(b,v)]
N=sum(w); H=sum(1<<i for i,z in enumerate(b) if z)
parts=sorted({H&~a[i] for i in verts[H]})
assert len(parts)==4 and all(sum(b[i] for i in verts[g])==8 for g in parts)
light=verts[full^H]
base={i:c for c,g in enumerate(parts) for i in verts[g]}
best=None
for lab in product(*[[c for c,g in enumerate(parts) if not a[i]&g] for i in light]):
    f=dict(base);f.update(zip(light,lab))
    within=sum(w[i]*w[j] for i,j in pairs if f[i]==f[j] and a[i]>>j&1)
    holes=sum(w[i]*w[j] for i,j in pairs if f[i]!=f[j] and not a[i]>>j&1)
    gain=sp.Poly(sp.expand(holes-5*within),K)
    key=tuple(gain.nth(z) for z in (2,1,0))
    if best is None or key>best[0]:best=(key,[f[i] for i in range(n)],within,holes,gain.as_expr())
dens=sp.factor(2*sum(w[i]*w[j] for i,j in pairs if a[i]>>j&1)/N**2)
clip=[sp.Poly(sp.expand(16*(N-w[i])*sum(w[j] for j in verts[a[i]])-9*N*N),K)
      for i in range(n)]
print("family",h,"omega",4,"b",b,"v",v,"N",N,"delta",dens,
      "labels,within,holes,gain",best[1:],"clip polynomials",Counter(p.as_expr() for p in clip))
assert all(all(c>=0 for c in sp.Poly(p.as_expr().subs(K,K+16),K).all_coeffs()) and
           p.eval(16)>0 for p in clip)
assert all(c>=0 for c in sp.Poly(best[-1].subs(K,K+16),K).all_coeffs()) and best[-1].subs(K,16)>0
# A concrete root isolation well inside the universal high-density region.
k0=10000;ww=[int(t.subs(K,k0)) for t in w];nn=sum(ww)
A=sp.Matrix([[(a[i]>>j)&1 for j in range(n)] for i in range(n)])
p=(A*sp.diag(*ww)).charpoly().as_poly()
intervals=p.intervals(eps=sp.Rational(1,10**11))
pos=[(l,u,m) for (l,u),m in intervals if l>0]
lo=sum(l*l*m for l,u,m in pos); hi=sum(u*u*m for l,u,m in pos)
print("k",k0,"bags",ww,"delta",dens.subs(K,k0),
      "positive quotient root multiplicities",[m for l,u,m in pos],
      "D=9n²/16-s+ outward /10^6",sp.floor(10**6*(sp.Rational(9,16)*nn**2-hi)),
      sp.ceiling(10**6*(sp.Rational(9,16)*nn**2-lo)))
```
