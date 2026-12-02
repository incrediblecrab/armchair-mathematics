```python
from functools import cache
from itertools import accumulate, combinations_with_replacement
from math import comb, factorial
from fractions import Fraction as Q

def mix(*terms):
    return tuple(sum(c*h[i] for c,h in terms) for i in range(len(terms[0][1])))

def negJ(d,terms,mono=False):
    a=[0]*(d+2)
    a[d]=int(mono)
    for c,h,j in terms:
        for i,v in enumerate(h):
            a[i]-=c*v
            a[i+j+1]+=c*v
    return tuple(accumulate(a[:-1]))

@cache
def features(q,r=6):
    @cache
    def G(k,i):
        if i in (0,k): return 1
        return G(k-1,i-1)+q**i*G(k-1,i)
    @cache
    def aff(k):
        return negJ(k+1,[(1,(1,),k+1)]+[(G(k,i)*q**(k-i),aff(i),k-i) for i in range(k)])
    @cache
    def subs(k,i,a,b):
        if not a:
            return [(b,1)] if i==0 and b>=2 else []
        s=q**(k-i)
        return [(v,h*G(k,i)) for v,h in (
            (b,1),(1,b*(s-1)),(0,(q+1-b)*(s-1)+(s-1)*(s-q)))
            if h and a+v>=2]
    @cache
    def line(k,a,b):
        terms=[(1,(1,),k+2),(b,aff(0),k+1)]
        for i in range(k+1):
            terms.append((a*G(k,i)*q**(k-i),aff(i),k+1-i))
            if i<k:
                terms.extend((c,line(i,a,v),k-i) for v,c in subs(k,i,a,b))
        return negJ(k+2,terms)
    @cache
    def high(d):
        return negJ(d,[(G(d,i),high(d-i),i) for i in range(1,d+1)],True)
    @cache
    def suffix(d,p):
        return negJ(d+3-p,[(G(d,i)*q**((3-p)*(d-i)),high(d-i),i+3-p)
                            for i in range(d+1)],True)
    m=r-3
    @cache
    def H(kind,a=0,b=0):
        if kind=='B': terms=[(1,(1,),suffix(m,0))]
        if kind=='F': terms=[(G(m,i)*q**(m-i),aff(i),suffix(m-i,1)) for i in range(m+1)]
        if kind=='T': terms=[(1,aff(0),suffix(m,1))]
        if kind=='L': terms=[(c,line(i,a,v),suffix(m-i,2)) for i in range(m+1)
                              for v,c in subs(m,i,a,b)]
        out=[0]*(r+1)
        for c,h,s in terms:
            for i,u in enumerate(h):
                for j,v in enumerate(s):
                    out[i+j]+=(-1)**r*c*u*v
        return tuple(out)
    return H

def gamma(h):
    n=len(h)-2
    assert h[-1]==0 and h[:-1]==h[:-1][::-1]
    g=[]
    for j in range(n//2+1):
        g.append(h[j]-sum(v*comb(n-2*i,j-i) for i,v in enumerate(g)))
    return tuple(g)

@cache
def vertices(q):
    H=features(q)
    L=lambda a,b:H('L',a,b)
    delta=lambda a,b,c,d:mix((1,L(a,b)),(-1,L(c,d)))
    V=[('triangle',gamma(mix((1,H('B')),(3,H('F')),(3,L(2,0)))))]
    def add(kind,slopes,seeds):
        for seed in seeds:
            h=mix((1,H(kind)),*((1,slopes[i]) for i in seed))
            for j,s in enumerate(slopes):
                V.append(((kind,seed,j),gamma(mix((1,h),(q+1-len(seed),s)))))
    add('F',[L(0,0),L(2,0),delta(3,0,2,0)],[(1,1,1),(2,1),(2,2)])
    thin=[delta(0,1,0,0),delta(0,2,0,1),delta(0,3,0,2),
          delta(1,1,1,0),delta(1,2,1,0+1),delta(2,1,2,0)]
    add('T',thin,list(combinations_with_replacement((3,4),3))+[(5,j) for j in (3,4,5)])
    return V

def margins(q,num,den,c):
    # z=(q-c/den)/2; clear denominators by using nz/dz.
    nz,dz=num*q-c,den
    return [4*nz*dz*B-5*dz*dz*A-4*nz*nz*C for _,(A,B,C) in vertices(q)]

def diffcol(seq):
    col=[]
    while seq:
        col.append(seq[0])
        seq=[a-b for a,b in zip(seq[1:],seq)]
    return col

# Look for a single affine separator even when the feasible interval in
# z/(q-1) becomes too narrow for the previous grid to detect.
for start in (2,3,4,5,8,16,32):
    good=[]
    for den in (2,4,6,8,10,12,16,24):
        num=den//2
        for c in range(2*den+1):
            if num*start<=c: continue
            if any(min(margins(q,num,den,c))<0 for q in (start,128,4096)):
                continue
            D=comb(6,2)+1+2
            vals=[margins(q,num,den,c) for q in range(start,start+D+2)]
            rows=[diffcol(list(h)) for h in zip(*vals)]
            assert all(h[-1]==0 for h in rows)
            flat=[v for h in rows for v in h[:-1]]
            if min(flat)>=0 and vals[0][0]>0:
                good.append((den,c,min(v for v in flat if v),sum(v>0 for v in flat),
                             sum(v==0 for v in flat),vals[0][0]))
        if good: break
    if good:
        print("rank 6 all q >=",start,"z=q/2-c/den; (den,c,min positive diff,#positive,#zero,base margin)",good,flush=True)
        for q in range(2,start):
            den=4
            options=[(i,min(margins(q,0,den,-i))) for i in range(1,4*q)
                     if min(margins(q,0,den,-i))>=0 and margins(q,0,den,-i)[0]>0]
            print("prefix q",q,"z=numerator/4; certified",options,flush=True)
        break
else:
    for q in (2,3,7,31,127,1021):
        print("diagnostic",q,[(Q(c,8),min(margins(q,4,8,c))) for c in range(3,10)],flush=True)

# Sharpness test: let h of the q+1 lines through a fixed point be full away
# from their common point. All other directions (including the center) empty.
# q^2 transverse lines contain h full directions each.
def pencil(q,h):
    H=features(q)
    return gamma(mix((1,H('B')),(q*h,H('F')),(h,H('L',q,0)),(q*q,H('L',h,0))))

for den in (2,3,4,5):
    for num in range(1,den):
        if Q(num,den).denominator!=den: continue
        # q=1 mod den; h=1+num*(q-1)/den, always >=2.
        start=1+den
        seq=[pencil(q,1+num*((q-1)//den)) for q in range(start,start+den*20,den)]
        leading=[]
        for s in zip(*seq):
            col=diffcol(list(s))
            k=max(i for i,v in enumerate(col) if v)
            assert k<19
            leading.append((k,Q(col[k],factorial(k)*den**k)))
        (ka,a),(kb,b),(kc,c)=leading
        assert ka+kc==2*kb
        print("pencil density",Q(num,den),"degrees/leading A,B,C",leading,"lim R",4*a*c/b**2,flush=True)

for q in (3,7,31,127,1021):
    g=pencil(q,(q+1)//2)
    a,b,c=g
    print("actual half-pencil",q,"gamma",g,"R",Q(4*a*c,b*b),flush=True)
```
