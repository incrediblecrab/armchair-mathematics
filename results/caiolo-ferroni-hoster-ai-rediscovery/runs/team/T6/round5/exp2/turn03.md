```python
from math import comb, gcd
from fractions import Fraction
from collections import Counter, defaultdict
from functools import cache
import sympy as sp
from sympy.polys.rings import ring

R,Q,P = ring("Q,P", sp.ZZ)

def gauss(n,z):
    rows = [[R.one]]
    for j in range(1,n+1):
        a = rows[-1]
        rows.append([R.one]+[a[i-1]+z**i*a[i] for i in range(1,j)]+[R.one])
    return rows

U,V = gauss(8,Q),gauss(9,P)

def symbolic_table():
    F = {(0,0): [R.one]}
    for r in range(1,11):
        for j in range(max(0,r-9),min(r,8)+1):
            k = r-j
            H,E = [R.zero]*(r+1),[R.zero]*(r+1)
            for i in range(j+1):
                for h in range(k+1):
                    d = r-i-h
                    if d == 0:
                        continue
                    w = (-1)**(d+1)*U[j][i]*V[k][h]*Q**((j-i)*h)
                    for n,v in enumerate(F[i,h]):
                        z = v*w
                        for e in range(d):
                            H[n+e] = H[n+e]+z
                        E[n+d] = E[n+d]+z
            F[j,k] = [u+v for u,v in zip(H,E)]
            assert H.pop()==0 and H==H[::-1]
            assert H[0]==Q**(comb(j,2)+j*k)*P**comb(k,2)
            if r<5 or j<1 or k<2:
                continue
            g=[]
            for n in range((r-1)//2+1):
                g.append(H[n]-sum((v*comb(r-1-2*l,n-l) for l,v in enumerate(g)),R.zero))
            iq=min(i for f in g for i,h in f)
            ip=min(h for f in g for i,h in f)
            c=0
            for f in g:
                for w in f.values():
                    c=gcd(c,int(w))
            yield (j,k),[{(i-iq,h-ip):int(w)//c for (i,h),w in f.items()} for f in g]

K=Fraction(4*178201367421248714302656*657927732820134002143,
           24492191457065583830661**2)

def packed_invariants(g):
    m=len(g)-1
    d=2*m-2
    nq=1+d*max(i for f in g for i,j in f)
    np=1+d*max(j for f in g for i,j in f)
    L=max(sum(abs(w) for w in f.values()) for f in g)
    bound=max(65536*L**d, (K.numerator+4*K.denominator)*L**2 if m==2 else 1)
    width=((2*bound).bit_length()+7)//8
    radix=1<<(8*width)
    def pack(f):
        pos,neg=bytearray(width*nq*np),bytearray(width*nq*np)
        for (i,j),w in f.items():
            n=width*(nq*j+i)
            (pos if w>=0 else neg)[n:n+width]=abs(w).to_bytes(width,"little")
        return int.from_bytes(pos,"little")-int.from_bytes(neg,"little")
    def unpack(z,div=1):
        sign=-1 if z<0 else 1
        data=abs(z).to_bytes(width*nq*np,"little")
        f={}
        carry=0
        for n in range(nq*np):
            w=int.from_bytes(data[n*width:(n+1)*width],"little")+carry
            carry=int(2*w>=radix)
            w=(w-carry*radix)*sign
            assert abs(w)<=bound and w%div==0
            if w:
                f[n%nq,n//nq]=w//div
        assert carry==0
        return f
    v=list(map(pack,g))
    assert unpack(v[0])==g[0]
    if m==2:
        a,b,c=v
        return unpack(b*b-4*a*c),unpack(K.numerator*b*b-4*K.denominator*a*c)
    if m==3:
        a,b,c,d=v
        return unpack(b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d),None
    a,b,c,d,e=v
    I=c*c-3*b*d+12*a*e
    J=72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    return unpack(4*I**3-J**2,27),None

@cache
def binrow(n):
    return [comb(n,j) for j in range(n+1)]

def shift_cert(f,power=1,diagonal=False,p0=2):
    # Q = p^power + u (or just p^power); then p = p0 + v.
    rows=defaultdict(lambda:defaultdict(int))
    for (i,j),w in f.items():
        if diagonal:
            rows[0][j+power*i]+=w
        else:
            for k,c in enumerate(binrow(i)):
                rows[k][j+power*(i-k)]+=c*w
    neg=nz=0
    constant=None
    for k,row in rows.items():
        v=[0]*(max(row)+1)
        for h,w in row.items():
            if w:
                for l,c in enumerate(binrow(h)):
                    v[l]+=w*c*p0**(h-l)
        if k==0:
            constant=v[0]
        nz+=sum(x!=0 for x in v)
        neg+=sum(x<0 for x in v)
    return (constant is not None and constant>0 and neg==0,neg,nz)

counts=Counter()
terms=Counter()
for (a,b),g in symbolic_table():
    D,T=packed_invariants(g)
    certs=[shift_cert(f) for f in (g[0],g[-1],D)]
    ok=all(z[0] for z in certs)
    counts[a+b,"all Q>=p>=2",ok]+=1
    terms[a+b]+=certs[-1][-1]
    if not ok:
        print("disc/LC/constant issue",(a,b),certs,flush=True)
        for diag,powr in ((True,1),(False,2)):
            print("physical subdomain",diag,powr,[shift_cert(f,powr,diag) for f in (g[0],g[-1],D)],flush=True)
    if T is not None:
        z1,z2=shift_cert(T,diagonal=True),shift_cert(T,power=2)
        counts[a+b,"below K7 for s=1 and s>=2",z1[0] and z2[0]]+=1
        if not (z1[0] and z2[0]):
            print("ratio bound issue",(a,b),z1,z2,flush=True)
    print("finished shape",(a,b),"disc bidegree",
          (max(i for i,j in D),max(j for i,j in D)),
          "shifted disc negatives,nonzeros",certs[-1][1:],flush=True)
print("certification counts:",sorted(counts.items()))
print("nonzero shifted discriminant coefficients by rank:",sorted(terms.items()))
```
