```python
from itertools import combinations
from math import comb, factorial
from time import monotonic
import sympy as sp

def triangle(m,h,s):
    w=[m,5,5,h,h,h]
    N=sum(w)
    lines={11,22,37}  # {0,1,3}, {1,2,4}, {0,2,5}
    if s==1:
        lines.add(56)
    for i,j in combinations(range(6),2):
        a=(1<<i)|(1<<j)
        if not any(a&b==a for b in lines):
            lines.add(a)
    F=[0]+[1<<i for i in range(6)]+sorted(lines)+[63]
    r=[0]+[1]*6+[2]*len(lines)+[3]
    size=[sum(w[j] for j in range(6) if b>>j&1) for b in F]
    top=len(F)-1
    subs=[[j for j in range(i) if F[i]&F[j]==F[j]] for i in range(top+1)]
    nb=(factorial(N).bit_length()+N+8)//8+1
    bits=8*nb
    B=1<<bits
    def pack(c):
        return int.from_bytes(b''.join(v.to_bytes(nb,'little') for v in c),'little')
    H=[None]*(top+1)
    H[top]=[1]
    e=[1]
    for j in range(1,N+1):
        e=[(i+1)*(e[i] if i<len(e) else 0)+(j-i)*(e[i-1] if i else 0)
           for i in range(j)]
        H[top].append(pack(e))
    for X in reversed(range(top)):
        base={}
        raw={}
        kernels={}
        for Y in range(X,top+1):
            if F[Y]&F[X]!=F[X]: continue
            q=r[Y]-r[X]
            v=size[Y]-size[X]
            lo=[Z for Z in subs[Y] if Z in base]
            if q:
                b=sum(base[Z]*(size[Y]-size[Z]) for Z in lo if r[Z]+1==r[Y])
                assert b%q==0
                base[Y]=b//q
            else:
                base[Y]=1
            ind=[0]*(q+1)
            for Z in lo+[Y]: ind[r[Z]-r[X]]+=base[Z]
            a=[sum((-1)**i*b*comb(v-i,t-i) for i,b in enumerate(ind) if i<=t)
               for t in range(v+1)]
            for Z in lo:
                for t,z in enumerate(raw[Z]): a[t]-=z
            raw[Y]=a
            kernels[Y]=[(-1)**q*z for z in a]
            if Y==top: mu=sum((-1)**(q-i)*b for i,b in enumerate(ind))
        vals=[]
        H[X]=vals
        for ell in range(size[X]+1):
            num=0
            for Y,a in kernels.items():
                q=r[Y]-r[X]
                total=ell+size[Y]-size[X]
                for t in range(q+2,len(a)):
                    if a[t]:
                        z=a[t]*H[Y][total-t]
                        num+=(z<<((t-q)*bits))-(z<<bits)
            v,rem=divmod(num,B-1)
            assert rem==0
            vals.append(mu+v)
            if ell<size[X]:
                for Y,a in kernels.items():
                    kernels[Y]=[a[0]]+[u+v for u,v in zip(a,a[1:])]+[a[-1]]
    bs=H[0][0].to_bytes((N-3)*nb,'little')
    c=[int.from_bytes(bs[i:i+nb],'little') for i in range(0,len(bs),nb)]
    assert c==c[::-1]
    return c

def gamma(c):
    d=len(c)-1
    g=[]
    for i in range(d//2+1):
        g.append(c[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    assert min(g)>0
    return g

def joint_certificate(gs,d):
    k=len(gs[0])-1
    # Search for a single list of k disjoint negative-root brackets
    # working for both polynomials. Floating point only suggests dyadics;
    # every sign used for certification is computed with integers.
    cache={}
    def signs(j):
        if j not in cache:
            e,f=divmod(j,64)
            a=round(2**(f/64)*65536)
            b=16-e
            if b<0:
                a<<=-b
                b=0
            twos=min((a&-a).bit_length()-1,b)
            a>>=twos
            b-=twos
            out=[]
            for g in gs:
                v=g[-1]
                for n,t in enumerate(reversed(g[:-1]),1):
                    v=(t<<(b*n))-a*v
                out.append((v>0)-(v<0))
            cache[j]=tuple(out)
        return cache[j]
    for step in (64,32,16,8,4,2,1):
        last=1
        count=0
        individual=[0]*len(gs)
        prev=[1]*len(gs)
        for j in range(-64*(d+8),64*(12+2*d.bit_length())+1,step):
            sig=signs(j)
            for i,v in enumerate(sig):
                if v and v!=prev[i]:
                    individual[i]+=1
                    prev[i]=v
            if sig[0] and all(v==sig[0] for v in sig) and sig[0]!=last:
                count+=1
                last=sig[0]
        inf=(-1)**k
        count+=(inf!=last)
        for i,v in enumerate(prev): individual[i]+=(inf!=v)
        assert count<=k and max(individual)<=k
        if count==k: return True,True,64//step
        if step==1 and min(individual)==k: return True,False,64//step
    return False,False,None

def fallback(c):
    x=sp.Symbol("x")
    p=sp.Poly.from_list(c[::-1],x,domain=sp.ZZ)
    a=p.sqf_part()
    d=a.degree()
    seq=[a]
    b=a.diff()
    while b:
        seq.append(b)
        rem=a.prem(b if b.LC()>0 else -b)
        a,b=b,-rem.primitive()[1]
    def var(vals):
        sig=[v>0 for v in vals if v]
        return sum(a!=b for a,b in zip(sig,sig[1:]))
    return (d,var([(-1)**q.degree()*q.LC() for q in seq]),
            var([q.TC() for q in seq]),var([q.LC() for q in seq]))

start=monotonic()
pairs=joint=inc=ginc=0
D=[]
tested=[]
for m in list(range(17,41))+[48,56,64,80,96,128]:
    for h in (2,3):
        a,b=[triangle(m,h,s) for s in (1,2)]
        d=len(a)-1
        ga,gb=gamma(a),gamma(b)
        assert b[0]-a[0]==h**3 and d==m+6+3*h
        ok,both,grid=joint_certificate((ga,gb),d)
        if not ok:
            for s,c in enumerate((a,b),1):
                cert=fallback(c)
                if cert!=(d,d,0,0):
                    print("CHECK",m,h,s,"Sturm",cert,"H* ascending",c,flush=True)
            print("FALLBACK",m,h,flush=True)
        pairs+=1
        joint+=both
        inc+=all(u<v for u,v in zip(a,b))
        ginc+=all(u<v for u,v in zip(ga,gb))
        D.append(d)
        if m in (17,40,64,96,128):
            print("m,h,d",m,h,d,"constant pair",(a[0],b[0]),"gamma degree",len(ga)-1,
                  "shared brackets",both,"grid subdivisions/octave",grid,
                  "seconds",round(monotonic()-start,1),flush=True)
    tested.append(m)
    if monotonic()-start>210: break
print("m tested",tested,"h=2,3","degree range",(min(D),max(D)),"pairs",pairs,
      "both gammas in common disjoint negative brackets",joint,
      "strict increases H*,gamma",(inc,ginc),flush=True)
```
