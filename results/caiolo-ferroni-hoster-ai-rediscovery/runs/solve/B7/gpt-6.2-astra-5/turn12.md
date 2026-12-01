```python
# A transversal family with a tunable density on every edge of a graph.
# Include coordinate columns e_i, and w_ij independent generic columns on
# span(e_i,e_j). For any flat, the saturated coordinates form a subset I;
# its remaining columns are a forest on V\I, contributing a Boolean factor.
from functools import lru_cache
from math import comb
from itertools import accumulate
import random,time,numpy as np,sympy as sp
def run(W,r):
    n=len(W);full=(1<<n)-1
    @lru_cache(None)
    def trees(A):
        if A&(A-1)==0:return 1
        V=[i for i in range(n) if (A>>i)&1]
        M=sp.Matrix([[sum(W[i][t] for t in V) if i==j else -W[i][j]
                      for j in V[1:]] for i in V[1:]])
        return int(M.det(method="bareiss"))
    @lru_cache(None)
    def forest(A):
        # Split according to the component of the smallest vertex.
        if not A:return (1,)
        a=A&-A;rem=A-a;s=rem;c=[0]*A.bit_count()
        while True:
            k=s.bit_count();b=trees(s+a)
            if b:
                for i,h in enumerate(forest(rem^s)):c[k+i]+=b*h
            if not s:break
            s=(s-1)&rem
        return tuple(c)
    @lru_cache(None)
    def fh(A,b,R):
        if not R:return (1,),(1,)
        dd=[0]*(R+2);corr=[0]*(R+1)
        s=A
        while True:
            c=forest(A^s);j=s.bit_count()
            for u in range(min(R-j,len(c)+b)):
                if u<0:continue
                N=sum(c[i]*comb(b,u-i) for i in range(max(0,u-b),min(u+1,len(c))))
                if not N:continue
                z=R-j-u;w=(-1)**(z+1)*N
                for i,v in enumerate(fh(s,u,j+u)[0]):
                    v*=w;dd[i]+=v;dd[i+z+1]-=v;corr[i+z]-=v
            if not s:break
            s=(s-1)&A
        f=tuple(accumulate(dd[:-1]));h=tuple(x+y for x,y in zip(f,corr))
        return f,h[:-1]
    return fh(full,0,r)[1]
def check(h):
    d=len(h)-1;g=[]
    assert h==h[::-1]
    for j in range(d//2+1):g.append(h[j]-sum(a*comb(d-2*i,j-i) for i,a in enumerate(g)))
    if len(g)==3:return g[1]**2>=4*g[0]*g[2],g
    D=len(g)-1;a=[v*g[0]**i*g[1]**(D-i) for i,v in enumerate(g)]
    roots=np.roots([b/max(a) for b in a[::-1]])
    if all(z.imag==0 and z.real<0 for z in roots):
        z=sorted(float(-v.real) for v in roots)
        for i,(l,r) in enumerate(zip(z,z[1:]),1):
            p,q=((l+r)/2).as_integer_ratio();v=a[-1];den=1
            for b in a[-2::-1]:den*=q;v=b*den-p*v
            if (-1)**i*v<=0:break
        else:return True,g
    poly=sp.Poly.from_list(g[::-1],sp.Symbol("x"))
    return all(t.count_roots(-sp.oo,0)==t.degree() for t,k in poly.sqf_list()[1]),g
rng=random.Random(582109);ct=0;start=time.monotonic()
while time.monotonic()-start<100:
    n=rng.choice([6,7,8,9]);r=rng.randint(5,n);W=[[0]*n for _ in range(n)]
    weights=[0,0,1,1,2,5,100,10000,10**9]
    for j in range(n):
        for i in range(j):W[i][j]=W[j][i]=rng.choice(weights)
    h=run(W,r);ok,g=check(h);ct+=1
    if not ok:
        print("EXACT FAILURE: rank,weights",r,W,"H",h,"gamma",g);break
print("checked",ct,"weighted graph transversal configurations")
```

