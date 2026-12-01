```python
from math import comb,isqrt
from functools import lru_cache as memo
import random

# Jointed bicircular matroid: columns e_i and e_i+t_e e_j for edges e=ij,
# over the rational function field in independent t_e's. Parallel graph edges
# are separate columns with independent parameters. A flat contains all joints
# on a subset U, all internal edges of U, and a forest on its complement.
def trial(n,W,r):
    zero=tuple([1]+[0]*n)
    @memo(None)
    def tree(S):
        # Split off the tree component on the far side of the first edge
        # on the path from the minimum vertex to the second minimum vertex.
        if S.bit_count()<=1:return 1
        a=S&-S;R=S^a;b=R&-R;out=0
        T=R
        while T:
            if T&b:
                wt=sum(W[a.bit_length()-1][i] for i in range(n) if (T>>i)&1)
                out+=wt*tree(S^T)*tree(T)
            T=(T-1)&R
        return out
    @memo(None)
    def forests(S):
        if not S:return zero
        a=S&-S;v=[0]*(n+1);T=S
        while T:
            if T&a and (c:=tree(T)):
                j=T.bit_count()-1
                for i,u in enumerate(forests(S^T)):
                    if u:v[i+j]+=c*u
            T=(T-1)&S
        return tuple(v)
    @memo(None)
    def fh(S,k,r):
        if r==0:return ((1,),(1,))
        f=[0]*(r+1);h=[0]*r;U=S
        while True:
            for j,c in enumerate(forests(S^U)):
                if not c:continue
                for l in range(min(k,r-1-j-U.bit_count())+1):
                    d=r-U.bit_count()-j-l;s=c*comb(k,l)*(-1)**(d+1)
                    for i,t in enumerate(fh(U,j+l,r-d)[0]):
                        z=s*t;f[i]+=z;h[i]+=z
                        if i+d+1<=r:f[i+d+1]-=z
                        if i+d<r:h[i+d]-=z
            if U==0:break
            U=(U-1)&S
        for i in range(1,r+1):f[i]+=f[i-1]
        for i in range(1,r):h[i]+=h[i-1]
        return tuple(f),tuple(h)
    return fh(2**n-1,0,r)[1]
def exact(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    m=len(g)-1;pn,pd=0,1
    for i in range(1,m):
        L=1<<max(16,16+(g[i+1].bit_length()-g[i-1].bit_length()+1)//2)
        a=isqrt(g[i-1]*L*L//g[i+1])
        if a*pd<=pn*L or sum(b*(-a)**j*L**(m-j) for j,b in enumerate(g))*(-1)**i<=0:break
        pn,pd=a,L
    else:return True
    import sympy as sp
    p=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
    return sum(k*v.count_roots(-sp.oo,0) for v,k in p.sqf_list()[1])==m
random.seed(7301);cnt=0
for n,nt in [(6,120),(7,100),(8,40),(9,20),(10,5)]:
 for _ in range(nt):
    W=[[0]*n for i in range(n)]
    for i in range(n):
        for j in range(i):
            W[i][j]=W[j][i]=random.choice([0,0,1,1,2,7,128,2**20])
    r=random.randint(max(5,n-3),n)
    h=trial(n,W,r);cnt+=1
    if not exact(h):print("failure",r,W,h);raise SystemExit
print("exact jointed bicircular multigraph tests",cnt)
```
