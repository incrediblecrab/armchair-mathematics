```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd, prod, isqrt
from time import monotonic
import base64, hashlib, zlib
import numpy as np
import sympy as sp

start=monotonic()
cases=[((0,1,2,19,30,38),13,31),((0,1,6,12,50,56),17,23),
       ((0,2,16,33,35,56),13,29),((0,2,29,43,44,52),17,67),
       ((0,3,14,29,31,43),19,None),((0,5,10,33,34,44),19,37)]
def sq(n):return n>=0 and isqrt(n)**2==n
@lru_cache(None)
def qr(p):return {j*j%p for j in range(1,p)}
def allowed(s,p):
    return [z for z in range(p) if len({(z-a)%p in qr(p) for a in s if (z-a)%p})<2]

# Determine ord(D mod p) by the existence of a function with divisor
# nP-n*infinity. Then calculate nD+T by interpolation, where T is an
# independently chosen etale degree-two divisor over Z/p^3. Translation
# avoids singular charts of the cyclic subgroup itself.
def tangent(s,p,limit=220,copies=1):
    M=p**3; L=prod(-a for a in s[1:])
    def conv(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]+=x*y
        return [v%M for v in c]
    f=[1]
    for a in s[1:]:f=conv(f,[-L//a,1])
    y=[L*L%M]; iv=pow(2*y[0],-1,M)
    for k in range(1,limit+4):
        y.append(((f[k] if k<len(f) else 0)-sum(y[i]*y[k-i] for i in range(1,k)))*iv%M)

    def rem(v,u,w,mod):
        a=b=0
        for z in reversed(v):a,b=(z-u*b)%mod,(a-w*b)%mod
        return a,b
    def times(v,t,u,w,mod):
        a,b=v;c,d=t
        return (a*c-u*b*d)%mod,(a*d+b*c-w*b*d)%mod
    def inv(v,u,w,mod):
        a,b=v;det=(a*(a-w*b)+u*b*b)%mod
        d=pow(det,-1,mod)
        return (a-w*b)*d%mod,-b*d%mod
    def supports():
        for w in range(p):
            for u in range(1,p):
                discr=(w*w-4*u)%p
                if not discr or discr in qr(p):continue
                F=rem(f,u,w,M)
                for b in range(1,p):
                    a=(F[1]+w*b*b)*pow(2*b,-1,p)%p
                    if (a*a-u*b*b-F[0])%p:continue
                    V=(a,b)
                    for _ in range(2):
                        v2=times(V,V,u,w,M)
                        t=times(tuple(A-B for A,B in zip(F,v2)),
                                inv(tuple(2*x for x in V),u,w,M),u,w,M)
                        V=tuple((A+B)%M for A,B in zip(V,t))
                    assert times(V,V,u,w,M)==F
                    yield u,w,V
                    break

    def solve(n,N,mod,T=None):
        # A-BY has pole N, vanishes to order n at P and also on T if given.
        m=N//2; k=(N-5)//2; odd=N%2
        cols=k+1
        Y=lambda j,h: y[j-h]%mod if j>=h else 0
        rr=[[Y(j,h) for h in range(cols)] for j in range(m+odd,n)]
        rhs=[int(not odd and j==m) for j in range(m+odd,n)]
        if T:
            u,w,V=T
            pairs=[]
            for h in range(cols):
                a=rem([Y(j,h) for j in range(m+1)],u,w,mod)
                b=times(rem([0]*h+[1],u,w,mod),V,u,w,mod)
                pairs.append(tuple((A-B)%mod for A,B in zip(a,b)))
            rr.extend([list(z) for z in zip(*pairs)]);rhs.extend([0,0])
        if odd:
            for j,row in enumerate(rr):rhs[j]=(rhs[j]-row.pop())%mod
        mat=np.array([row+[r] for row,r in zip(rr,rhs)],dtype=np.int64)%mod
        d=cols-odd
        for h in range(d):
            piv=np.flatnonzero(mat[h:,h]%p)
            if not len(piv):return
            j=h+int(piv[0])
            if j!=h:mat[[j,h]]=mat[[h,j]]
            mat[h]=mat[h]*pow(int(mat[h,h]),-1,mod)%mod
            v=mat[:,h].copy();v[h]=0
            mat=(mat-v[:,None]*mat[h])%mod
        if np.any(mat[d:,-1]):return
        B=list(map(int,mat[:d,-1]))+([1] if odd else [])
        A=[sum(y[j-h]*B[h] for h in range(min(j+1,len(B))))%mod for j in range(m+1)]
        assert odd or A[-1]==1
        assert all(sum(y[j-h]*B[h] for h in range(min(j+1,len(B))))%mod==0 for j in range(m+1,n))
        return A,B
    order=None
    for n in range(5,limit+1):
        if solve(n,n,p) is not None:order=n;break
    if order is None:return
    results=[]
    for T in supports():
        u,w,V=T
        sol=solve(order,order+4,M,T)
        assert sol is not None
        A,B=sol
        assert rem(A,u,w,M)==times(rem(B,u,w,M),V,u,w,M)
        aa=conv(A,A);fb=conv(f,conv(B,B))
        norm=[((aa[j] if j<len(aa) else 0)-(fb[j] if j<len(fb) else 0))%M
              for j in range(max(len(aa),len(fb)))]
        assert len(norm)==order+5 and not any(norm[:order])
        # Normalize the quartic quotient to (X²+wX+u)(X²+w1 X+u1).
        c=[v*pow(norm[-1],-1,M)%M for v in norm[order:]]
        w1=(c[3]-w)%M;u1=(c[2]-u-w*w1)%M
        assert c==conv([u,w,1],[u1,w1,1])
        assert (u1-u)%p==(w1-w)%p==0
        power=p
        if (u1-u)%(p*p)==(w1-w)%(p*p)==0:power=p*p
        du,dw=(u1-u)//power,(w1-w)//power
        h=times((du,dw),inv(tuple(2*x for x in V),u,w,p),u,w,p)
        I,J=-h[1]%p,-(h[0]-w*h[1])%p
        results.append((order,power,I,J,(u,w,*V),(u1,w1)))
        if len(results)==copies:
            assert len({t[:4] for t in results})==1
            return results

control=tangent((0,1,2,29,52,53),19,copies=2)
print("Translated-chart positive control",control,flush=True)
# Turn 17 used 44D, which can be a multiple of the modulus-p order.
n,power,I,J=control[0][:4]
assert 44%n==0 and power==19 and (44//n*I%19,44//n*J%19)==(18,18)

def known_points(s):
    out=[]
    for v in range(1,41):
        for u in range(-250,301):
            if gcd(u,v)!=1:continue
            f=prod(u-v*a for a in s)
            if f>0 and sq(f):
                out.append((u,v))
    return out

unproved=[]
for s,p,repl in cases:
    assert not allowed(s,p)
    D=tangent(s,p,copies=2)
    print("Original prime",s,p,"(order,precision divisor,I,J,T,U_out)",D,flush=True)
    if D and D[0][3]:continue
    if repl:
        assert not allowed(s,repl)
        D=tangent(s,repl,copies=2)
        print("Replacement",s,repl,D,flush=True)
        if D and D[0][3]:continue
    pts=known_points(s)
    print("Finite known nonbranch z",s,pts,flush=True)
    done=False
    for l in map(int,sp.primerange(5,402)):
        if len({a%l for a in s})<6:continue
        R=allowed(s,l)
        branch={a%l for a in s}
        witnesses={a%l:(a,1) for a in s}
        for u,v in pts:
            if v%l and not all(sq((u-v*a)*u) for a in s):
                witnesses[u*pow(v,-1,l)%l]=(u,v)
        if not set(R)<=witnesses.keys():continue
        if l==p:continue
        D=tangent(s,l,limit=230,copies=2)
        if not D:continue
        n,k,I,J=D[0][:4];L=prod(-a for a in s[1:])
        if not J or any((I if z==0 else J-I*L*pow(z,-1,l))%l==0 for z in R):continue
        print("All disks exhausted",s,l,"finite admissible disks with known z",
              [(z,witnesses[z]) for z in R],"and the two infinities",D,flush=True)
        done=True;break
    if not done:unproved.append(s)
print("Sextuple shapes requiring a combinatorial replacement:",unproved,flush=True)

# If a six-shape itself is still unverified, cover the ENTIRE face of the
# 13-mask search containing it. No access to the other sextuple manifests
# is required. Only fully proved, good-prime exclusions prune this tree.
qraw=zlib.decompress(base64.b85decode("c-jrd(Uz(p006*)fPjQTNJL~>O6FRzRIdI1m)$#012PC80tjai1Du1LKtv#>05L#WMi{~jumX|-QjQ46InTI2OkgU2C?PL1Q4v}JCP5`Jm*jt>$|{97D(8wag~b+Zb*40w8kd@EG%GYzH4!!AHK+|0rr-vc9n`zbSXkR!Sz6gbSgiM4?16M(?=tHUbGdd@IVRmkIN%Q09Ed)EgGbhr+84@m=|$<8K8os?+lK5KY8qBILN;a92z7$T7Wp=JEwyc_+Df+Acf@tfcHDGAcc43G?U}kWY%knigt>rA4{1+*&kjA`_Z!<w-2*p(e!%S@>;Q&<yO6hmoC0k^;X}0x(galp5U#Aba(`9kiuw^>M%s?jj%qjRder8YjT5|1c$nyUV%=2wsX9#3O<OzR@FSWZ<$khhM&pdHGZ|*u&*C(1-3;bC3HPeGD}NW=qii4Q_|X1o+!H)w_K5Hv$t}_`79sK>Zu%%LQMOT?;<kzA5b^wL-7gqY7886X<Pv%$d{0a!c1y*W_%&@pQeE1+1kww}7nxt`{4&kU`WJY;v-IY-cip~W`r!C6?Z^2KN=qIW@?7X+;XjKEiy9VvS?cp*Pm4P)eEw764}MnkUdivup6g~_ZMXX43f3=+-)j2m@U`c!Yrnqv{sZ20J-G"))
quart={(0,*qraw[j:j+3]) for j in range(0,len(qraw),3)}
def canon(t):
    t=sorted(t);v=tuple(a-t[0] for a in t);g=gcd(*v);v=tuple(x//g for x in v)
    return min(v,tuple(v[-1]-x for x in v[::-1]))
def put(B,x):
    while x:
        k=x.bit_length()-1
        if k not in B:B[k]=x;return
        x^=B[k]
@lru_cache(None)
def factors(n):return tuple(map(int,sp.factorint(n)))
@lru_cache(maxsize=180000)
def loc(p,a):
    assert a
    v=0
    while a%p==0:a//=p;v^=1
    return v+2*((a%8)//2 if p==2 else int(pow(a%p,(p-1)//2,p)!=1))
def rank(s):
    choices=[]
    for a in s:
        v=[a-b for b in s if a!=b];L=prod(v);e=sorted(-L//x for x in v)
        g=gcd(*(x-e[0] for x in e));H=1
        for p in factors(g):
            while g%(p*p)==0:g//=p*p;H*=p
        t=tuple((x-e[0])//(H*H) for x in e);choices.append((t[-1],t))
    _,e=min(choices)
    P=sorted({2}.union(*(factors(b-a) for a,b in combinations(e,2))))
    G=(-1,*P);d=len(G);rows={}
    for j in range(d):put(rows,sum(1<<(j+i*d) for i in range(5)))
    def membership(B,cols):
        for i,w in enumerate(cols):
            for k in sorted(B,reverse=True):
                if w>>k&1:w^=B[k]
            cols[i]=w
        for j in range(max(cols).bit_length()):
            put(rows,sum(((v>>j)&1)<<i for i,v in enumerate(cols)))
    B={};put(B,6);put(B,24)
    membership(B,[int(j==0)<<i for i in range(5) for j in range(d)])
    for p in P:
        k=3 if p==2 else 2;B={}
        def sample(h,den=1):
            t=[h-den*r for r in e]
            if 0 in t:
                j=t.index(0);t[j]=prod(t[:j]+t[j+1:])
            a,b,c,f,g=(loc(p,v) for v in t)
            if not (a^b^c^f^g):put(B,a|(b<<k)|(c<<(2*k))|(f<<(3*k))|(g<<(4*k)))
        for r in e:sample(r)
        if p==2:
            for j in range(1,32,2):sample(j,4)
        scale=1
        while len(B)<2*k and scale<=8*p*p*e[-1]:
            for r in e:
                for j in (range(1,8,2) if p==2 else range(1,p)):sample(r+j*scale)
                if len(B)==2*k:break
            scale*=p
        assert len(B)<=2*k
        if len(B)==2*k:membership(B,[loc(p,j)<<(k*i) for i in range(5) for j in G])
    return 5*d-len(rows)-4
certs={};nodes=Counter();pruned=Counter()
@lru_cache(None)
def excluded(s):
    if s in unproved:return False
    ps=[p for p in (7,11,13,17,19,23,29,31)
        if len({a%p for a in s})==6 and not allowed(s,p)]
    if not ps:return False
    r=rank(s);assert r>=0
    if r>1:return False
    for p in ps:
        D=tangent(s,p,limit=100) if r else None
        if r and (not D or not D[0][3]):continue
        certs[s]=(p,r,D[0][:4] if D else None);return True
    return False
def visit(t,available):
    nodes[len(t)]+=1
    if len(t)==13:return t
    for j,x in enumerate(available):
        if len(available)-j<13-len(t):break
        u=t+(x,)
        if max(u)-min(u)>56:continue
        if any(canon(v+(x,)) in quart for v in combinations(t,3)):
            pruned[4]+=1;continue
        if any(excluded(canon(v+(x,))) for v in combinations(t,5)):
            pruned[6]+=1;continue
        found=visit(u,available[j+1:])
        if found:return found
    return None
for s in unproved:
    assert s[-1]>28
    available=[i for i in range(s[-1]-56,57) if i not in s]
    result=visit(s,available)
    print("Whole normalized face",s,"survivor",result,"nodes",dict(nodes),"prunes",dict(pruned),
          "additional shape certificates",len(certs),flush=True)
if certs:
    rows=bytes(x for s in sorted(certs) for x in (*s[1:],certs[s][0]))
    print("Additional strict sextuple rows (5 offsets,prime), SHA256",
          hashlib.sha256(rows).hexdigest(),"base85/zlib",
          base64.b85encode(zlib.compress(rows,9)).decode(),flush=True)
print("Elapsed",round(monotonic()-start,1),flush=True)
```
