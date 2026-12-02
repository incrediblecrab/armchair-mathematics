```python
from functools import cache, reduce
from itertools import product
from fractions import Fraction
from math import comb, factorial, gcd
from time import monotonic

# Rebuild from scratch. Bound the coefficient 1-norm in Q=q-2,S=s-2
# alongside the calculation; this makes balanced-digit decoding exact.
@cache
def gb(q,n,k):
    if k==0 or k==n:
        return 1
    return gb(q,n-1,k-1)+q**k*gb(q,n-1,k)

@cache
def span(s,j,k,bound):
    if k<j:
        return 0
    n=(s**j-1)//(s-1)
    if bound:
        c=comb(n+k-1,k) if k else 1
        return c+sum(gb(s,j,h)*span(s,h,k,True) for h in range(j))
    if k>n:
        return 0
    return comb(n,k)-sum(gb(s,j,h)*span(s,h,k,False) for h in range(j))

@cache
def eligible(s,j,k,deficiency,bound):
    return sum(gb(s,j,h)*span(s,h,k,bound)
               for h in range(max(0,k-deficiency+1),min(j,k)+1))

def lower(r,terms,want_h,bound):
    layers=[[0]*(1+j//2) for j in range(r)]
    for m,j,f in terms:
        for i,v in enumerate(f):
            layers[j][i]+=m*v
    def transform(offset):
        z=[0]*(1+(r-offset)//2)
        for j,layer in enumerate(layers):
            h=r-j
            for k in range((h-offset)//2+1):
                c=comb(h-offset-k,k)
                if not bound and (h+1+k)%2:
                    c=-c
                for i,v in enumerate(layer):
                    z[i+k]+=c*v
        return tuple(z)
    return transform(0), transform(1) if want_h else None

@cache
def prod_f(q,i,k,bound):
    if not i+k:
        return (1,)
    return lower(i+k,((gb(q,i,u)*comb(k,v),u+v,prod_f(q,u,v,bound))
                      for u in range(i+1) for v in range(k+1)
                      if u+v<i+k),False,bound)[0]

def gammas(a,bmax,q,s,bound=False):
    fs,gs=[],[]
    for j in range(bmax+1):
        terms=[(gb(s,j,h),a+h,fs[h]) for h in range(j)]
        for i in range(a):
            first=gb(q,a,i)
            for k in range(a+j-i):
                n=eligible(s,j,k,a-i,bound)
                if n:
                    terms.append((first*n,i+k,prod_f(q,i,k,bound)))
        f,g=lower(a+j,terms,True,bound)
        fs.append(f)
        gs.append(g)
    return gs

def power_coeffs(values):
    dif=list(values)
    newton=[]
    for k in range(len(values)):
        v,r=divmod(dif[0],factorial(k))
        assert not r
        newton.append(v)
        dif=[b-a for a,b in zip(dif,dif[1:])]
    p=[]
    for k in reversed(range(len(newton))):
        nxt=[0]+p
        for i,v in enumerate(p):
            nxt[i]-=k*v
        nxt[0]+=newton[k]
        p=nxt
    return p

def balanced(n,bits):
    base=1<<bits
    mask=base-1
    while n:
        c=n&mask
        if c>=base//2:
            c-=base
        yield c
        n=(n-c)>>bits

L=factorial(13)
def construct(a):
    bm=14-a
    dq=comb(a,2)
    bounds=gammas(a,bm,3,3,True)
    bits=2+(L*max(map(max,bounds))).bit_length()
    B=1<<bits
    rows=[gammas(a,bm,q,B+2) for q in range(2,3+dq)]
    anchor=gammas(a,bm,5,7)
    for b in range(max(3,9-a),bm+1):
        P=[]
        for i,bd in enumerate(bounds[b]):
            p={(m,n):c for m,z in enumerate(power_coeffs(
                [L*row[b][i] for row in rows]))
               for n,c in enumerate(balanced(z,bits)) if c}
            assert sum(map(abs,p.values()))<=L*bd
            assert sum(c*3**m*5**n for (m,n),c in p.items())==L*anchor[b][i]
            P.append(p)
        yield b,P

def encode(p,stride,width):
    arr=[0]*(1+max(m+stride*n for m,n in p))
    for (m,n),c in p.items():
        arr[m+stride*n]=c
    base=1<<(8*width)
    sign=1 if arr[-1]>0 else -1
    carry=0
    chunks=[]
    for c in arr:
        carry,dig=divmod(sign*c+carry,base)
        chunks.append(dig.to_bytes(width,'little'))
    assert not carry
    return sign*int.from_bytes(b''.join(chunks),'little')

def digits(v,width):
    n=abs(v)
    sign=1 if v>=0 else -1
    buf=n.to_bytes((n.bit_length()+7)//8,'little')
    carry=0
    base=1<<(8*width)
    for k in range(0,len(buf),width):
        u=int.from_bytes(buf[k:k+width],'little')+carry
        carry=int(2*u>=base)
        yield sign*(u-carry*base)
    if carry:
        yield sign

def kurtz_certificate(P):
    content=reduce(gcd,(c for p in P for c in p.values()))
    P=[{ij:c//content for ij,c in p.items()} for p in P]
    dq=max(m for p in P for m,n in p)
    norm=max(sum(map(abs,p.values())) for p in P)
    width=((10*norm**2).bit_length()+7)//8
    stride=2*dq+1
    f=[encode(p,stride,width) for p in P]
    cuts=[list(digits(f[i]**2-4*f[i-1]*f[i+1],width))
          for i in range(1,len(f)-1)]
    return all(z[0]>0 and min(z)>=0 for z in cuts),sum(
        sum(c<0 for c in z) for z in cuts)

# Common fixed rational separators: every coefficient of the field-parameter
# polynomial has the required weak sign, and the constant coefficient is strict.
def separators(P):
    d=len(P)-1
    cols=list(set().union(*(p.keys() for p in P)))
    cols.remove((0,0))
    cols=[(0,0)]+sorted(cols, key=lambda e:-(e[0]+e[1]))
    vec=[tuple(p.get(k,0) for p in P) for k in cols]
    cuts=[]
    for mag in grid:
        sign=(-1)**(len(cuts)+1)
        n,h=-mag.numerator,mag.denominator
        weights=[sign*n**i*h**(d-i) for i in range(d+1)]
        def score(v):
            return sum(c*w for c,w in zip(v,weights))
        if score(vec[0])>0 and all(score(v)>=0 for v in vec[1:]):
            cuts.append(mag)
            if len(cuts)==d-1:
                break
    return tuple(str(-m) for m in cuts)

grid=sorted({Fraction(j,12)*Fraction(2)**e for e in range(-23,17)
             for j in range(12,24)})
start=monotonic()
uniform=[]
for a in range(3,12):
    for b,P in construct(a):
        d=len(P)-1
        endpoints=all(p[(0,0)]>0 and min(p.values())>=0 for p in (P[0],P[-1]))
        all_positive=all(p[(0,0)]>0 and min(p.values())>=0 for p in P)
        cuts=separators(P)
        kcert,nneg=kurtz_certificate(P)
        certified=(kcert and all_positive) or (endpoints and len(cuts)==d-1)
        if certified:
            uniform.append((a,b))
        print((a,b),"endpoint/coefficient positivity",endpoints,all_positive,
              "Kurtz",kcert,"negative Kurtz coefficients",nneg,
              "common cuts from 0",cuts,"uniform",certified,flush=True)
    prod_f.cache_clear()

print("uniform on the entire q,s >= 2 quadrant:",len(uniform),uniform,
      "seconds",round(monotonic()-start,1))
```
