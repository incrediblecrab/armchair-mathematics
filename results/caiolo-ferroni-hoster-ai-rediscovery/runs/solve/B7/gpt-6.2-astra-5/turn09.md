```python
# Cofamilies not covered by the preceding searches: duals of parallel
# blow-ups of binary matroids. Work on the SMALL lattice of the primal N.
# If K is a cyclic set spanning W, the lower interval of N* below E\K
# is the lattice of (N/W)* plus |W|-|K| coloops.
from functools import lru_cache
from math import comb
from collections import Counter
import itertools,random,time,numpy as np,sympy as sp

def rk(cols):
    b={}
    for v in cols:
        while v:
            i=v.bit_length()
            if i not in b:b[i]=v;break
            v^=b[i]
    return len(b)

def dual_h(mult):
    cols=list(mult);k=rk(cols);n=sum(mult.values());r=n-k
    full=(1<<len(cols))-1
    fs={full}
    for l in range(1,1<<max(cols).bit_length()):
        hp=sum(1<<i for i,v in enumerate(cols) if (l&v).bit_count()%2==0)
        fs.update([f&hp for f in fs])
    F=sorted(fs,key=int.bit_count);L=len(F)
    size=[sum(mult[v] for i,v in enumerate(cols) if f>>i&1) for f in F]
    dim=[rk(v for i,v in enumerate(cols) if f>>i&1) for f in F]
    above=[[j for j in range(i,L) if f&F[j]==f] for i,f in enumerate(F)]
    # S[i,j] counts spanning subsets of (N|j)/i by size. To obtain cyclic
    # spanning subsets remove all cases with nonempty set of coloops:
    # every spanning subset is its cyclic core plus a basis modulo that core.
    S={};C={};bases={}
    for i in reversed(range(L)):
        for j in above[i]:
            a=size[j]-size[i];d=dim[j]-dim[i]
            s=[comb(a,z) for z in range(a+1)]
            proper=[u for u in above[i] if u<j and F[u]&F[j]==F[u]]
            for u in proper:
                for z,b in enumerate(S[i,u]):s[z]-=b
            S[i,j]=s;bases[i,j]=s[d]
            c=s.copy()
            for u in proper:
                h=dim[j]-dim[u];b=bases[u,j] if u!=i else s[d]
                for z,v in C[i,u]:c[z+h]-=v*b
            assert min(c)>=0
            C[i,j]=[(z,b) for z,b in enumerate(c) if b]
    @lru_cache(None)
    def fh(i,t):
        R=n-size[i]-(k-dim[i])+t
        if not R:return (1,),(1,)
        # For a lower interval N_j^* plus a Boolean factor, l of our
        # existing t coloops remain. Group by type before recursing.
        terms=Counter()
        for j in above[i]:
            for z,b in C[i,j]:
                nt=size[j]-size[i]-z
                for l in range(t+1):
                    if i==j and l==t:continue
                    terms[j,nt+l]+=b*comb(t,l)
        diff=[0]*(R+2);corr=[0]*(R+1)
        for (j,u),b in terms.items():
            f=fh(j,u)[0];d=R-len(f)+1
            assert d>0
            w=(-1)**(d+1)*b
            for z,v in enumerate(f):
                a=v*w
                diff[z]+=a;diff[z+d+1]-=a;corr[z+d]-=a
        f=list(itertools.accumulate(diff[:-1]))
        h=[a+b for a,b in zip(f,corr)]
        assert h[-1]==0 and h[:-1]==h[-2::-1]
        return tuple(f),tuple(h[:-1])
    return fh(0,0)[1]

def gamma(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):g.append(h[j]-sum(a*comb(d-2*i,j-i) for i,a in enumerate(g)))
    return g
def check(g):
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    d=len(g)-1;a=[v*g[0]**i*g[1]**(d-i) for i,v in enumerate(g)]
    roots=np.roots([b/max(a) for b in a[::-1]])
    if all(z.imag==0 and z.real<0 for z in roots):
        z=sorted(float(-v.real) for v in roots)
        for i,(l,r) in enumerate(zip(z,z[1:]),1):
            p,q=((l+r)/2).as_integer_ratio();v=a[-1];den=1
            for b in a[-2::-1]:den*=q;v=b*den-p*v
            if (-1)**i*v<=0:break
        else:return True
    poly=sp.Poly.from_list(g[::-1],sp.Symbol("x"))
    return all(t.count_roots(-sp.oo,0)==t.degree() for t,k in poly.sqf_list()[1])

assert dual_h({1:4})==(3,11,3) # dual of four parallel points is U(3,4)
rng=random.Random(5986631);start=time.monotonic();cnt=0
for it in range(6000):
    k=rng.choices([2,3,4,5,6],[1,8,7,3,1])[0]
    cols=rng.sample(range(1,2**k),rng.randint(k,min(2**k-1,18)))
    mult=Counter(cols)
    for _ in range(rng.randint(max(0,k+5-len(cols)),max(0,k+26-len(cols)))):
        mult[rng.choice(cols)]+=1
    h=dual_h(mult);g=gamma(h);cnt+=1
    if not check(g):
        print("EXACT FAILURE: binary primal column multiplicities",dict(mult),"dual H",h,"gamma",g);break
    if time.monotonic()-start>110:break
print("checked",cnt,"dual binary configurations")
```
