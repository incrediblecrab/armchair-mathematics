```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd, isqrt, lcm, prod
from sympy import factorint, primerange
import time, hashlib

@lru_cache(None)
def fac(n): return tuple((int(p),int(k)) for p,k in factorint(n).items())
def model(S):
    L=lcm(*S[1:])
    C=L*prod(p for p,k in fac(prod(S[1:])//L) if k%2)
    E=tuple(-C//s for s in S[1:])
    V=isqrt(prod(-e for e in E))
    assert V*V==prod(-e for e in E)
    return C,E,V
def insert(B,n):
    while n:
        k=n.bit_length()-1
        if k not in B: B[k]=n; return
        n^=B[k]
def reduce_bits(B,n):
    for k in sorted(B,reverse=True):
        if (n>>k)&1: n^=B[k]
    return n
@lru_cache(None)
def qr(p): return {j*j%p for j in range(1,p)}
def sc(n,p):
    assert n
    v=0
    while n%p==0: v^=1; n//=p
    return v | (({1:0,3:3,5:2,7:1}[n%8] if p==2 else int(n%p not in qr(p)))<<1)
def upper(E):
    basis=[(-1,30),(-1,24)]
    P={2}
    for e,f in combinations(E,2): P.update(p for p,k in fac(abs(e-f)))
    for p in sorted(P):
        clusters=defaultdict(list)
        for i,e in enumerate(E): clusters[e%p].append(i)
        for I in clusters.values():
            for j in I[1:]: basis.append((p,(1<<I[0])|(1<<j)))
    tors=[tuple(r-e if r!=e else prod(r-f for f in E if f!=r) for e in E) for r in E]
    rows={}
    for p in sorted(P):
        w=3 if p==2 else 2
        goal=6 if p==2 else 4
        def code(D): return sum(sc(d,p)<<(w*i) for i,d in enumerate(D[:4]))
        B={}
        for D in tors+[tuple(-e for e in E)]: insert(B,code(D))
        for k in range(12):
            if len(B)==goal: break
            for r in sorted(set(e%p**(k+1) for e in E)):
                if len(B)==goal: break
                for j in range(1,9 if p==2 else p):
                    if j%p==0: continue
                    D=tuple(r+j*p**k-e for e in E)
                    if 0 not in D and sc(prod(D),p)==0:
                        insert(B,code(D))
                        if len(B)==goal: break
        if len(B)!=goal: continue
        rr=[0]*(4*w)
        for j,(d,m) in enumerate(basis):
            z=sc(d,p)
            c=reduce_bits(B,sum(z<<(w*i) for i in range(4) if (m>>i)&1))
            while c:
                b=c&-c; c-=b; rr[b.bit_length()-1]|=1<<j
        for row in rr: insert(rows,row)
    return len(basis),len(rows)

# Mumford arithmetic modulo p^2, only in charts with unit denominators.
# A collision of two multiples at a generic reduced divisor computes the
# first formal-log digits without doing arithmetic near the identity.
def tangent(E,V,p):
    m=p*p
    def tr(a):
        while a and not a[-1]: a.pop()
        return a
    def sub(a,b):
        return tr([((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0))%m
                   for i in range(max(len(a),len(b)))])
    def mul(a,b):
        if not a or not b: return []
        z=[0]*(len(a)+len(b)-1)
        for i,v in enumerate(a):
            for j,w in enumerate(b): z[i+j]+=v*w
        return tr([v%m for v in z])
    def dm(a,b):
        assert b and b[-1]==1
        a=a[:]; q=[0]*max(0,len(a)-len(b)+1)
        while len(a)>=len(b):
            k=len(a)-len(b); c=a[-1]; q[k]=c
            for i,h in enumerate(b): a[k+i]=(a[k+i]-c*h)%m
            tr(a)
        return tr(q),a
    def div(a,b):
        q,r=dm(a,b); assert not r
        return q
    def rem(a,b): return dm(a,b)[1]
    def inv(a,u):
        a=rem(a,u)+[0,0]
        if len(u)==2: d=a[0]; adj=[1]
        else:
            assert len(u)==3
            adj=[(a[0]-u[1]*a[1])%m,-a[1]%m]
            d=(a[0]*adj[0]+u[0]*a[1]*a[1])%m
        return mul(adj,[pow(d,-1,m)]) if d%p else None
    F=[1]
    for e in E: F=mul(F,[-e%m,1])
    v=V%m; iv=pow(2*v,-1,m)
    slope=F[1]*iv%m
    d2=([0,0,1],tr([v,slope]))
    def reduced(L,u,deg4):
        if deg4 and (len(L)!=4 or L[3]%p==0): return None
        h=div(sub(F,mul(L,L)),u)
        assert len(h)==3 and h[-1]%p
        h=mul(h,[pow(h[-1],-1,m)])
        out=(h,rem(sub([],L),h))
        assert not rem(sub(F,mul(out[1],out[1])),h)
        return out
    d3=reduced(tr([v,slope,(F[2]-slope*slope)*iv%m]),[0,0,0,1],False)
    D=[None,([0,1],[v]),d2,d3]
    def add(A,B,double):
        u,z=A; h,w=B
        if double:
            i=inv(mul([2],w),h)
            if i is None: return None
            k=rem(mul(div(sub(F,mul(z,z)),u),i),h)
        else:
            i=inv(u,h)
            if i is None: return None
            k=rem(mul(sub(w,z),i),h)
        L=sub(z,sub([],mul(u,k)))
        return reduced(L,mul(u,h),len(u)+len(h)==6)
    seen={}
    for n in range(2,(isqrt(p)+2)**4+7):
        if n>=len(D):
            d=None
            for j in range(1,min(n//2,18)+1):
                if D[j] is not None and D[n-j] is not None:
                    d=add(D[n-j],D[j],2*j==n)
                    if d is not None: break
            D.append(d)
        if D[n] is None: continue
        u,z=D[n]; w=inv(mul([2],z),u)
        if (u[1]**2-4*u[0])%p==0 or w is None: continue
        key=tuple(h%p for h in u+((z+[0,0])[:2]))
        if key not in seen: seen[key]=n; continue
        a=seen[key]
        # At a root r of u, delta r/p = -(delta u/p)(r)/u'(r).
        # Sum over both roots via the linear coefficient of the remainder.
        du=[((u[i]-D[a][0][i])%m)//p for i in range(2)]
        H=rem(mul(sub([],du),w),u)
        l0=((H+[0,0])[1])%p
        l1=((rem(mul([0,1],H),u)+[0,0])[1])%p
        return (a,n,tuple(u),tuple(z),tuple(D[a][0]),l0,l1)
    return None

t=time.monotonic()
certs={}; rankhist=Counter(); method=Counter(); example=None
for b,c in combinations(range(2,52),2):
    if (b,c)>(53-c,53-b): continue
    S=(0,1,b,c,52,53)
    C,E,V=model(S)
    dim,nrows=upper(E)
    weight=1 if b+c==53 else 2
    rankhist[dim-nrows-4]+=weight
    if dim-nrows-4>1: continue
    for p in map(int,primerange(7,84)):
        roots={-s%p for s in S}
        if len(roots)!=6: continue
        sq=qr(p); ns=set(range(1,p))-sq
        allowed=[h for h in range(p) if not (
            {(h+s)%p for s in S}&sq and {(h+s)%p for s in S}&ns)]
        if any(h not in roots for h in allowed): continue
        d=tangent(E,V,p)
        if d is None: continue
        l0,l1=d[-2:]
        # h=infinity gives X=0. Finite branch disks contain only a known
        # Weierstrass point if the annihilator is nonzero there; h=0
        # gives the quintic point at infinity. p>=7 permits the usual
        # one-zero residue-disk bound for a nonvanishing differential.
        if not l1: continue
        if any((l0 if not h else l1-l0*C*pow(h,-1,p))%p==0 for h in allowed):
            continue
        certs[b,c]=certs[53-c,53-b]=(p,d[0],d[1],l0,l1)
        method["uses branch disks" if allowed else "only infinity disks"]+=weight
        if example is None or ((b,c)==(2,20)):
            example=(S,C,E,V,dim,nrows,p,allowed,d)
        break
print("rank upper bounds (all 1225 pairs)",sorted(rankhist.items()))
print("certified pair exclusions (including reflections)",len(certs),dict(method))
print("worked certificate (S,C,E,V,ambient dim,row rank,p,allowed h,"
      "(a,n,u_n,v_n,u_a,log0,log1))",example)
print("exclusions by b: bit c in hex word means pair (b,c) excluded")
print(" ".join(f"{sum(1<<c for c in range(b+1,52) if (b,c) in certs):x}"
               for b in range(2,51)))
data="".join(f"{b},{c}:{','.join(map(str,certs[b,c]))}\n" for b,c in sorted(certs))
print("certificate transcript SHA256",hashlib.sha256(data.encode()).hexdigest(),
      "seconds",round(time.monotonic()-t,2))
```
