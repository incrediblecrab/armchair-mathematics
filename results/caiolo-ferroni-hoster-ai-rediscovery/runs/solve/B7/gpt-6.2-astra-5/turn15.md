```python
# Project PG(n-1,q) generically subject to rank bounds on a flag V_1<...<V_n.
# Column i of the generic projection has support rows 1,...,b_i. For a rational
# subspace with pivot set I the image rank is min_i(b_i + |I outside [i]|):
# row-echelon basis vectors have independent generic coordinates in their
# allowed rows. The subspace is closed iff it contains V_i for every tight i.
from math import comb
from itertools import accumulate
import time, random, numpy as np, sympy as sp

def calc(b,q):
    n=len(b);m=1<<n;r=b[-1];lo=[(1<<j)-1 for j in range(n+1)]
    ranks=[];valid=[];layers=[[] for _ in range(r+1)]
    for s in range(m):
        ds=[(s&k).bit_count()-u for k,u in zip(lo,[0]+b)]
        d=max(ds);j=s.bit_count()-d
        ranks.append(j);v=all((s&k)==k for k,t in zip(lo,ds) if t==d)
        valid.append(v)
        if v:layers[j].append(s)
    f={};qpow=[q**j for j in range(n*n+1)]
    for j,L in enumerate(layers):
        for s in L:
            if not j:f[s]=(1,);continue
            dif=[0]*(j+2);rem=[0]*(j+1)
            # Precompute the cell exponents by a subset recursion.
            ix=[i for i in range(n) if (s>>i)&1]
            t=(s-1)&s
            while True:
                if valid[t]:
                    u=ranks[t];gap=j-u
                    inv=sum((t>>(i+1)).bit_count() for i in ix if not ((t>>i)&1))
                    w=(-1)**(gap+1)*qpow[inv]
                    for i,a in enumerate(f[t]):
                        v=w*a;dif[i]+=v;dif[i+gap+1]-=v;rem[i+gap]-=v
                if not t:break
                t=(t-1)&s
            f[s]=tuple(accumulate(dif[:-1]))
            if s==m-1:
                h=[x+y for x,y in zip(f[s],rem)]
                assert h[-1]==0 and h[:-1]==h[-2::-1]
                return h[:-1]
def check(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):g.append(h[j]-sum(a*comb(d-2*i,j-i) for i,a in enumerate(g)))
    D=len(g)-1;a=[v*g[0]**i*g[1]**(D-i) for i,v in enumerate(g)]
    roots=np.roots([b/max(a) for b in a[::-1]])
    if all(z.imag==0 and z.real<0 for z in roots):
        z=sorted(float(-v.real) for v in roots)
        for i,(l,r) in enumerate(zip(z,z[1:]),1):
            p,q=((l+r)/2).as_integer_ratio();v=a[-1];den=1
            for b in a[-2::-1]:den*=q;v=b*den-p*v
            if (-1)**i*v<=0:break
        else:return True,g
    p=sp.Poly.from_list(g[::-1],sp.Symbol("x"))
    return all(t.count_roots(-sp.oo,0)==t.degree() for t,k in p.sqf_list()[1]),g
rng=random.Random(582109);ct=0;start=time.monotonic()
while time.monotonic()-start<100:
    n=rng.choice([8,9,10,11,12]);r=rng.randint(5,n-1);q=rng.choice([2,3,7,31,257])
    w=[1]*(r-1)+[0]*(n-r);rng.shuffle(w);b=list(accumulate([1]+w))
    h=calc(b,q);ok,g=check(h);ct+=1
    if not ok:
        print("EXACT FAILURE: flag rank bounds,q",b,q,"H",h,"gamma",g);break
print("checked",ct,"flag-constrained projections")
```
