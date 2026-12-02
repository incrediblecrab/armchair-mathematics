```python
from functools import cache, reduce
from itertools import product
from math import comb, factorial, gcd
from time import monotonic
import decimal

try:
    from gmpy2 import mpz as Big
    backend = "gmpy2"
except ImportError:
    try:
        from flint import fmpz as Big
        backend = "flint"
    except ImportError:
        Big = decimal.Decimal
        backend = "decimal"
print("exact packing backend:", backend, flush=True)

@cache
def gb(q,n,k):
    if k==0 or k==n:
        return 1
    return gb(q,n-1,k-1)+q**k*gb(q,n-1,k)

@cache
def span(s,j,k,bd):
    if k<j:
        return 0
    n=(s**j-1)//(s-1)
    if bd:
        return (comb(n+k-1,k) if k else 1)+sum(
            gb(s,j,h)*span(s,h,k,True) for h in range(j))
    if k>n:
        return 0
    return comb(n,k)-sum(gb(s,j,h)*span(s,h,k,False) for h in range(j))

@cache
def elig(s,j,k,defic,bd):
    return sum(gb(s,j,h)*span(s,h,k,bd) for h in
               range(max(0,k-defic+1),min(j,k)+1))

def lower(r,terms,want_h,bd):
    layers=[[0]*(1+j//2) for j in range(r)]
    for m,j,f in terms:
        for i,v in enumerate(f):
            layers[j][i]+=m*v
    def tr(off):
        z=[0]*(1+(r-off)//2)
        for j,row in enumerate(layers):
            h=r-j
            for k in range((h-off)//2+1):
                c=comb(h-off-k,k)
                if not bd and (h+1+k)%2:
                    c=-c
                for i,v in enumerate(row):
                    z[i+k]+=c*v
        return tuple(z)
    return tr(0),tr(1) if want_h else None

@cache
def pf(q,i,k,bd):
    if not i+k:
        return (1,)
    return lower(i+k,((gb(q,i,u)*comb(k,v),u+v,pf(q,u,v,bd))
                      for u in range(i+1) for v in range(k+1) if u+v<i+k),
                 False,bd)[0]

def gammas(a,b,q,s,bd=False):
    fs,gs=[],[]
    for j in range(b+1):
        terms=[(gb(s,j,h),a+h,fs[h]) for h in range(j)]
        for i in range(a):
            first=gb(q,a,i)
            for k in range(a+j-i):
                n=elig(s,j,k,a-i,bd)
                if n:
                    terms.append((first*n,i+k,pf(q,i,k,bd)))
        f,g=lower(a+j,terms,True,bd)
        fs.append(f)
        gs.append(g)
    return gs

def power_coeffs(y):
    f=list(y)
    nc=[]
    for k in range(len(f)):
        v,r=divmod(f[0],factorial(k))
        assert not r
        nc.append(v)
        f=[b-a for a,b in zip(f,f[1:])]
    p=[]
    for k in reversed(range(len(nc))):
        z=[0]+p
        for i,v in enumerate(p):
            z[i]-=k*v
        z[0]+=nc[k]
        p=z
    return p

def balanced(n,bits):
    B=1<<bits
    while n:
        c=n&(B-1)
        if c>=B//2:
            c-=B
        yield c
        n=(n-c)>>bits

L=factorial(13)
def construct(a,bs):
    bmax=max(bs)
    bounds=gammas(a,bmax,3,3,True)
    bits=2+(L*max(map(max,bounds))).bit_length()
    rows=[gammas(a,bmax,q,1<<bits) for q in range(comb(a,2)+1)]
    anchor=gammas(a,bmax,5,7)
    for b in bs:
        P=[]
        for i,bd in enumerate(bounds[b]):
            p={(m,n):c for m,z in enumerate(power_coeffs(
                [L*row[b][i] for row in rows]))
               for n,c in enumerate(balanced(z,bits)) if c}
            assert sum(map(abs,p.values()))<=L*bd
            assert sum(c*5**m*7**n for (m,n),c in p.items())==L*anchor[b][i]
            P.append(p)
        yield b,P

def normalize(P):
    m0=min(m for p in P for m,n in p)
    n0=min(n for p in P for m,n in p)
    g=reduce(gcd,(c for p in P for c in p.values()))
    return [{(m-m0,n-n0):c//g for (m,n),c in p.items()} for p in P]

@cache
def row(n):
    return tuple(comb(n,k)<<(n-k) for k in range(n+1))

def shift(p):
    z,out={},{}
    for (m,n),c in p.items():
        for i,w in enumerate(row(m)):
            z[i,n]=z.get((i,n),0)+c*w
    for (i,n),c in z.items():
        for j,w in enumerate(row(n)):
            out[i,j]=out.get((i,j),0)+c*w
    return {k:v for k,v in out.items() if v}

def pack(p,stride,width,base):
    arr=[0]*(max(i+stride*j for i,j in p)+1)
    for (i,j),c in p.items():
        arr[i+stride*j]=c
    sg=1 if arr[-1]>0 else -1
    carry=0
    chunks=[]
    for v in arr:
        carry,dig=divmod(sg*v+carry,base)
        chunks.append(str(dig).zfill(width) if backend=="decimal"
                      else dig.to_bytes(width,"little"))
    assert not carry
    if backend=="decimal":
        z=Big("".join(chunks[::-1]))
        return z if sg==1 else z.copy_negate()
    return sg*Big(int.from_bytes(b"".join(chunks),"little"))

def summarize(z,w,B,stride,corner):
    sg=1 if z>=0 else -1
    if backend=="decimal":
        buf=format(z.copy_abs(),"f")
        it=(int(buf[max(0,k-w):k]) for k in range(len(buf),0,-w))
    else:
        n=abs(int(z))
        buf=n.to_bytes((n.bit_length()+7)//8,"little")
        it=(int.from_bytes(buf[k:k+w],"little") for k in range(0,len(buf),w))
    pos=neg=carry=0
    first=None
    for e,x in enumerate(it):
        x+=carry
        carry=int(2*x>=B)
        c=sg*(x-carry*B)
        if e==0:
            assert c==corner
        pos+=c>0
        neg+=c<0
        if c<0 and first is None:
            first=(e%stride,e//stride)
    if carry:
        pos+=sg>0
        neg+=sg<0
    return pos,neg,first

def dims(p):
    return max(i for i,j in p),max(j for i,j in p),sum(map(abs,p.values()))

def ctxt(ctx,bits,dx,dy):
    if backend=="decimal":
        w=(bits*30103)//100000+3
        base=10**w
        ctx.prec=w*(dx+1)*(dy+2)+100
        ctx.Emax,ctx.Emin=decimal.MAX_EMAX,decimal.MIN_EMIN
        ctx.traps[decimal.Rounded]=ctx.traps[decimal.Inexact]=True
    else:
        w=(bits+8)//8
        base=1<<(8*w)
    return w,base

def ratio_bound(P,i,k):
    p=P[i-1:i+2]
    dx,dy,z=map(max,zip(*(dims(v) for v in p)))
    dx*=2
    dy*=2
    with decimal.localcontext() as ctx:
        w,B=ctxt(ctx,(2*(k+1)*z*z).bit_length(),dx,dy)
        a,b,c=[pack(v,dx+1,w,B) for v in p]
        corner=p[1][0,0]**2-k*p[0][0,0]*p[2][0,0]
        res=summarize(b*b-k*a*c,w,B,dx+1,corner)
        return corner>0 and res[1]==0

def test_cut(P,A,D,i,lo,hi):
    # Evaluate the retained alternating terms at -A/D. Both numerator
    # and denominator have already had their common monomial removed.
    ax,ay,an=dims(A)
    bx,by,bn=dims(D)
    terms=[dims(P[j]) for j in range(lo,hi+1)]
    dx=max(x+(j-lo)*ax+(hi-j)*bx for j,(x,y,n) in zip(range(lo,hi+1),terms))
    dy=max(y+(j-lo)*ay+(hi-j)*by for j,(x,y,n) in zip(range(lo,hi+1),terms))
    bound=sum(n*an**(j-lo)*bn**(hi-j) for j,(x,y,n) in zip(range(lo,hi+1),terms))
    with decimal.localcontext() as ctx:
        w,B=ctxt(ctx,(2*bound).bit_length(),dx,dy)
        av,bv=[pack(v,dx+1,w,B) for v in (A,D)]
        z=pack(P[hi],dx+1,w,B)*(-1)**((hi-i)%2)
        bp=1
        for j in range(hi-1,lo-1,-1):
            bp=bp*bv
            z=z*av+(-1)**((j-i)%2)*pack(P[j],dx+1,w,B)*bp
        corner=sum((-1)**((j-i)%2)*P[j][0,0]*A[0,0]**(j-lo)*D[0,0]**(hi-j)
                   for j in range(lo,hi+1))
        res=summarize(z,w,B,dx+1,corner)
        return corner>0 and res[1]==0,res

start=monotonic()
unresolved=[]
for a,bs in ((8,(5,6)),(9,(3,4,5)),(10,(3,4)),(11,(3,))):
    for b,P0 in construct(a,bs):
        raw=normalize(P0)
        P=[shift(p) for p in raw]
        assert all(min(p.values())>0 for p in P)
        d=len(P)-1
        # The cuts z_i=2*g[i-1]/g[i] are strictly increasing. Once
        # g[i]^2>2*g[i-1]*g[i+1], omitted alternating tails on each
        # side are nonnegative if their closest term has positive sign.
        strong=[ratio_bound(P,i,4) for i in range(1,d)]
        middle=[i for i in range(1,d) if not strong[i-1]]
        assert all(ratio_bound(P,i,2) for i in middle)
        print((a,b),"indices not certified by 4:",middle,flush=True)
        for i in middle:
            if monotonic()-start>210:
                print("time guard at",a,b,i,flush=True)
                raise SystemExit
            ar,dr=normalize([raw[i-1],raw[i]])
            A={k:2*v for k,v in shift(ar).items()}
            D=shift(dr)
            spans=sorted({(max(0,i-l),min(d,i+r))
                          for l,r in product((1,3,5,7),repeat=2)},
                         key=lambda k:(k[1]-k[0],k))
            passed=False
            for lo,hi in spans:
                if hi-lo<3:
                    continue
                passed,summary=test_cut(P,A,D,i,lo,hi)
                if passed:
                    print("  i,lo,hi,pos,neg",i,lo,hi,*summary[:2],flush=True)
                    break
            if not passed:
                unresolved.append((a,b,i))
                print("  not certified:",i,summary,flush=True)
    pf.cache_clear()
print("unresolved indices using adaptive cuts:",unresolved,
      "seconds",round(monotonic()-start,1))
```
