```python
from math import comb, factorial
from fractions import Fraction as Q
from functools import cache
from itertools import permutations
import numpy as np

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def stable(L):
    return tuple((-1)**i*C(L+1-i,i) for i in range((L+1)//2+1))

@cache
def pinned(r,ell):
    # N! times the contribution of one chain conditional on exactly t
    # internal elements preceding the final layer minimum in the EL order.
    N=r-1+int(ell!=0)
    d=(r-1)//2
    pref={0:(1,)}
    rows=[[0]*(d+1) for t in range(N+1)]
    for j in [*range(1,r-1),r]:
        end=min(j,r-1)
        out=[0]*(d+1)
        for p,f in pref.items():
            if p and j-p<2: continue
            marked=p<ell<=end
            h=end-p+int(marked)
            tot=end+int(0<ell<=end)
            w=(2*(ell-p) if marked else 1)
            fac=stable(max(0,j-p-2-int(p>0)))
            if j<r:
                for i,x in enumerate(f):
                    for v,y in enumerate(fac):
                        out[i+v+1]+=x*y*w*C(tot,h)
            else:
                g=[0]*(d+1)
                for i,x in enumerate(f):
                    for v,y in enumerate(fac):
                        g[i+v]+=x*y*w
                for t in range(N-h+1):
                    mul=C(N-t,h)
                    for i,x in enumerate(g): rows[t][i]+=mul*x
        if j<r:
            while len(out)>1 and not out[-1]: out.pop()
            pref[j]=tuple(out)
    assert all(min(p)>=0 for p in rows)
    return rows

def direct(r,ell):
    layers=[]; N=0
    for i in range(1,r):
        b=1+int(i==ell)
        layers.append(tuple(range(N,N+b)))
        N+=b
    rows=[[0]*((r-1)//2+1) for _ in range(N+1)]
    for word in permutations(range(1,N+1)):
        labs=[min(word[j] for j in layer) for layer in layers]
        S={i+1 for i,(a,b) in enumerate(zip(labs,labs[1:])) if a<b}
        if any(i+1 in S for i in S): continue
        for t in range(labs[-1]):
            rows[t][len(S)]+=1
    return rows

for r in range(4,8):
    for ell in range(r):
        assert direct(r,ell)==pinned(r,ell)
print("Pinned rows agree entrywise with direct EL-label enumeration, r=4,...,7.")

def actual(r,ell,m):
    N=r-1+int(ell!=0)
    rows=pinned(r,ell)
    return tuple(sum(C(N+m-t-1,m-1)*p[j] for t,p in enumerate(rows))/
                 Q(C(N+m,m)*factorial(N)) for j in range((r-1)//2+1))

def single(r,n,c):
    G=actual(r,0,n-r+1)
    ordinary=C(n,r-1)-c*C(n-c,r-c)-C(n-c,r-1-c)
    out=[v*factorial(r-1)*ordinary for v in G]
    for ell in range(c-1,r):
        mult=C(n-c,r-c)*C(c,2)*C(ell-1,c-2)*factorial(c-2)*factorial(r-c)
        for i,v in enumerate(actual(r,ell,n-r)):
            out[i]+=v*mult
    return tuple(out)

assert single(5,8,2)==(15,256,155)
assert single(5,8,5)==(34,537,307)

def ev(p,z):
    a,b=-z.numerator,z.denominator
    v=0
    for j,x in enumerate(reversed(p)): v=v*a+x*b**j
    return v

def certify(rows):
    d=len(rows[0][1])-1
    left=[(0.,None) for _ in range(d-1)]
    right=[(float('inf'),None) for _ in range(d-1)]
    for key,p in rows:
        nz=[i for i,v in enumerate(p) if v]
        if not nz: continue
        a,b=nz[0],nz[-1]
        roots=np.roots([float(Q(v,p[b])) for v in p[a:b+1][::-1]])
        if any(v.real>=0 or abs(v.imag)>1e-8*max(1,abs(v.real)) for v in roots):
            return None,("root proposal",key)
        rr=[0.]*a+sorted(-v.real for v in roots)+[float('inf')]*(d-b)
        for j in range(d-1):
            if rr[j]>left[j][0]: left[j]=(rr[j],key)
            if rr[j+1]<right[j][0]: right[j]=(rr[j+1],key)
    nodes=[]
    for j,((lo,kl),(hi,kh)) in enumerate(zip(left,right),1):
        if not 0<lo<hi<float('inf'):
            return None,("gap",j,kl,kh,round(lo,7),round(hi,7))
        for w in [.5,.4,.6]:
            t=lo**(1-w)*hi**w
            for b in [max(5,int(3/t)),max(120,int(50/t)),10**15]:
                z=Q(float(t)).limit_denominator(b)
                if lo<float(z)<hi and all((-1)**j*ev(p,z)>0 for _,p in rows if any(p)):
                    break
            else: continue
            break
        else: return None,("sign verification",j)
        nodes.append(str(z))
    return nodes,None

for r in range(5,41):
    raw=[]; prefixes=[]
    for ell in range(r):
        acc=[0]*((r-1)//2+1)
        for t,p in enumerate(pinned(r,ell)):
            raw.append(((ell,t),p))
            acc=[x+y for x,y in zip(acc,p)]
            prefixes.append(((ell,t),acc))
    nodes,err=certify(raw)
    if err:
        nodes2,err2=certify(prefixes)
        # Prefix sums suffice for any nonincreasing distribution on t,
        # since w_t=binom(N+m-t-1,m-1)/binom(N+m,m) is nonincreasing.
        print("r",r,"unrestricted pinning:",err,"decreasing-law prefix cone:",
              err2 or nodes2,flush=True)
    else:
        print("r",r,"unrestricted pinning certified, nodes:",nodes,flush=True)
```
