```python
from collections import Counter
from functools import lru_cache

def bits(f):
    while f:
        b=f&-f
        yield b.bit_length()-1
        f-=b

def mul(a,b):
    if a.bit_count()<b.bit_count():
        a,b=b,a
    out=0
    for i in bits(b):
        out^=a<<i
    return out

def divmod2(a,b):
    q=0
    while a.bit_length()>=b.bit_length():
        j=a.bit_length()-b.bit_length()
        a^=b<<j
        q|=1<<j
    return q,a

def gcd(a,b):
    while b:
        a,b=b,divmod2(a,b)[1]
    return a

def dil(a,s):
    return sum(1<<(s*i) for i in bits(a))

def rev(a,n):
    return int(f"{a:0{n}b}"[::-1],2)

ODD=sum(1<<j for j in range(1,401,2))

@lru_cache(None)
def mdim(W,u,r):
    U,R=dil(u,3),dil(r,3)
    p=mul(U,R)
    nq=W+2-max(U.bit_length(),R.bit_length())
    if nq<=0: return 0
    f=p//(p&-p)
    rad=divmod2(f,gcd(f,(f&ODD)>>1))[0]
    if any(i%11 for i in bits(rad)): return 0
    rows=[0]*(2*W+1)
    for i in bits(p):
        for j in range(nq):
            rows[i+2*j]|=1<<j
    eq=[a for i,a in enumerate(rows) if (i-W)%11]
    for g,omit in ((R,(W+1)//2),(U,(W-1)//2)):
        for t in (0,omit,W):
            eq.append(sum(1<<(t-i) for i in bits(g) if 0<=t-i<nq))
    b={}
    for v in eq:
        while v:
            j=v.bit_length()
            if j not in b:
                b[j]=v
                break
            v^=b[j]
    return nq-len(b)

# Apply the square condition AFTER projecting the horizontal grid onto
# 3*s+j*i, where i is the outer x-column and s its z index. For 3∤j,
# only columns 0 and 3 merge. Projected masks are unions, not XORs.
# Subtract the already-square specialization of AB. Residue 0 mod 3
# of the correction involves ONLY the two extreme columns. Residues
# j,2j involve one interior column each. Their nonzero corrections
# must have the same square class for every j after the stated shift,
# since the unknown interior cofactor is independent of j.
def test(n,u,r,a,b,c,d):
    # a,b,c,d = A0,B0,A3,B3, all in forward z order.
    N=max(u.bit_length(),r.bit_length())
    U,R=dil(u,2),dil(r,2)
    Ubar,Rbar=dil(rev(u,N),2),dil(rev(r,N),2)
    refs=[0,0]
    for j in (v for i in range(n-1,0,-1) if i%3 for v in (i,-i)):
        s=max(-j,0)
        a0,b0=a<<s,b<<s
        a3,b3=c<<(j+s),d<<(j+s)
        da,db=a0&a3,b0&b3
        if not (da or db): continue
        correction=mul(da,b0^b3)^mul(db,a0^a3)^mul(da,db)
        if correction&ODD: return 0
        for h,v in enumerate(((mul(da,R)^mul(db,U))<<((j+s)&1),
                              (mul(da,Ubar)^mul(db,Rbar))<<(s&1))):
            if not v: continue
            if refs[h] and mul(v,refs[h])&ODD: return 1
            if not refs[h]: refs[h]=v
    return 2

for k in (5,9,11,10):
    n,W=2*k+2,6*k+5
    ends=[(1,4,1,4),(8,2,8,2)]
    if k in (5,10):
        ends += [(a,a,rev(a,4),rev(a,4)) for a in range(1,16)]
    sig={}
    for a,b,c,d in ends:
        sig.setdefault(((a&1,b&1,c>>3,d>>3),(c&1,d&1,a>>3,b>>3)),[]).append((a,b,c,d))
    counts=Counter()
    live=Counter()
    ex=[]
    for u in range(1,2<<((n-1)//3)):
        for r in range(1,2<<((n-1)//3)):
            if u==r or gcd(u,r)!=1: continue
            U,R=dil(u,2),dil(r,2)
            fs=(mul(u,U),mul(u,R),mul(r,R),mul(r,U))
            nt=n+1-max(f.bit_length() for f in fs)
            eligible={}
            for lo in (0,1):
                for hi in (0,1):
                    if nt==1 and lo!=hi: continue
                    sl=tuple(lo*(f&1) for f in fs)
                    sh=tuple(hi*int(f.bit_length()+nt-2==n-1) for f in fs)
                    if (sl,sh) in sig: eligible[lo,hi]=sig[sl,sh]
            if not eligible or not mdim(W,u,r): continue
            for (lo,hi),endlist in eligible.items():
                for body in range(1<<max(0,nt-2)):
                    T=(hi<<(nt-1))|(body<<1)|lo
                    if not T: continue
                    a,b,cr,dr=(mul(T,f) for f in fs)
                    stage=test(n,u,r,a,b,rev(cr,n),rev(dr,n))
                    counts[stage]+=len(endlist)
                    if stage==2:
                        live[u,r]+=len(endlist)
                        if len(ex)<8: ex.append((hex(u),hex(r),hex(T),endlist))
    print("k",k,"(endpoint tuple,ratio,T) rejected residue 0 / rejected interior / live",
          [counts[j] for j in range(3)],"live by (u,r)",sorted(live.items()),
          "examples",ex,flush=True)
```
