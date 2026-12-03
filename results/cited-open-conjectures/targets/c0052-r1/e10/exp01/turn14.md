```python
from math import comb
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict

# Can the degree-3 anchor and its preceding inflections be separated
# by rational barriers depending only on total size, rather than composition?
def B(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(12000)
def edges(a,b,c,r):
    out=[]
    for u in range(min(r,(10-b-c)//2)+1):
        m=b+c+2*u
        U,uu=B(a+r-u,u),B(a+r-u-1,u-1)
        if not U: continue
        for y in range((b+r)%2,m+1,2):
            z=m-y; j=(b+r-y)//2; k=(c+r-z)//2
            if min(j,k)<0: continue
            Y=b+r-j; Z=c+r-k
            V,v=B(Y,j),B(Y-1,j-1)
            W,w=B(Z,k),B(Z-1,k-1)
            e=(U*V-uu*v)*W-(uu*V+U*v+2*uu*v)*w
            if e: out.append(((a+r-2*u,y,z),e))
    return out

def ins(F,r):
    G=defaultdict(int)
    for abc,w in F.items():
        for xyz,e in edges(*abc,r): G[xyz]+=w*e
    return G

def test(N,F):
    b=N%2
    def coeff(d,j):
        return F.get((N+1-2*(d+b),2*j+b,2*(d-j)+b),0)
    a,e=coeff(3,0),coeff(3,1)
    c,e4,g=[coeff(4,j) for j in range(3)]
    k=(2*c-2*e4+g,12*c-2*g,2*c+2*e4+g)
    C=(8*k[1]-4*b*k[0],48*k[2]-4*(2+b)**2*k[1],-4*(4+b)**2*k[2])
    def good(x):
        m,h=x.numerator,x.denominator
        def at(z): return z[0]*h*h+z[1]*m*h+z[2]*m*m
        return at(k)<0<at(C)
    v=Q(e-3*a,e+a)
    assert good(v)
    # Discard candidate left/right grid points as soon as any composition
    # excludes them. The common quadratic lobe is an interval.
    if N not in data: data[N]=[v,v,1,511,0]
    R=data[N]
    R[0]=min(R[0],v); R[1]=max(R[1],v); R[4]+=1
    while R[2]<=R[3] and not good(Q(R[2],512)): R[2]+=1
    while R[2]<=R[3] and not good(Q(R[3],512)): R[3]-=1
    assert R[2]<=R[3]

data={}
def rec(F,N):
    if N>=8: test(N,F)
    for r in range(1,18-N): rec(ins(F,r),N+r)
rec({(1,0,0):1},0)
for N in list(range(18,49))+[60,61,80,81,120,121,240,241]:
    patterns=[(N,),(1,)*N,(2,)*(N//2)+(1,)*(N%2)]
    for k in (1,2,4,N//4,N//2):
        patterns.extend([(N-k,k),(k,N-k),(1,)*k+(N-k,),(N-k,)+(1,)*k])
    for p in set(patterns):
        F={(1,0,0):1}
        for r in p: F=ins(F,r)
        test(N,F)

# Look for a single law u(N)=c+z/N, where v<u(N) and K(u)<0<C(u).
# For values below the continuous sample range the law will be tested
# by exact adjoints, not inferred from these samples.
for b in (0,1):
    sub=[(N,R) for N,R in sorted(data.items()) if N%2==b]
    feasible=[]
    for den in range(2,65):
        for num in range(1,den):
            base=Q(num,den)
            if not ((Q(3,4) if not b else Q(1,2))<base<
                    (Q(17,20) if not b else Q(13,20))): continue
            for cut in (8,10,12,16,20,24,32):
                ran=[(N,R) for N,R in sub if N>=cut]
                lo=max(N*(R[1]-base) for N,R in ran)
                hi=min(N*(Q(R[3],512)-base) for N,R in ran)
                if lo>=hi: continue
                choices=[Q(j,k) for k in range(1,33)
                         for j in range(max(0,(lo*k).__floor__()+1),(hi*k).__ceil__())]
                if not choices: continue
                slope=min(choices,key=lambda x:(x.denominator,-min(x-lo,hi-x)))
                feasible.append((cut,base.denominator+slope.denominator,-min(slope-lo,hi-slope),base,slope))
                break
    print("beta",b,"best laws: (first N, base, slope)",
          [(c,B,z) for c,_,__,B,z in sorted(set(feasible))[:6]],flush=True)
    for N,R in sub:
        if N>35 and N not in (48,60,61,240,241): continue
        lo,hi,l,h,num=R
        left=next((x for x in (Q(2,3) if not b else Q(9,20),
                                Q(1,2),Q(2,5)) if Q(l,512)<=x<lo),None)
        rights=[Q(j,k) for k in range(1,65)
                for j in range((hi*k).__floor__()+1,(Q(h,512)*k).__floor__()+1)]
        right=min(rights,key=lambda x:(x.denominator,-min(x-hi,Q(h,512)-x))) if rights else None
        print("N cases lower upper anchor-max upper-lobe-grid",N,num,left,right,
              (hi*10000).__ceil__(),h,flush=True)
```
