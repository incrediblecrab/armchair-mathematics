```python
from functools import cache
from itertools import accumulate, combinations_with_replacement
from math import comb
from fractions import Fraction as Q
import numpy as np

# Every actual coloring is a triangle plus a nonnegative sum of insertion
# generators. A generator may have zero leading coefficient: only the triangle
# needs STRICT separator signs. Try proving the signs for all field sizes.
def negJ(d, terms, mono=False):
    a = [0]*(d+2)
    a[d] = int(mono)
    for c,h,j in terms:
        for i,v in enumerate(h):
            a[i] -= c*v
            a[i+j+1] += c*v
    return tuple(accumulate(a[:-1]))

def mix(*terms):
    return tuple(sum(c*h[j] for c,h in terms) for j in range(len(terms[0][1])))

@cache
def generators(q):
    @cache
    def G(n,i):
        if i==0 or i==n: return 1
        return G(n-1,i-1)+q**i*G(n-1,i)

    @cache
    def aff(k):
        return negJ(k+1,[(1,(1,),k+1)]+[
            (G(k,i)*q**(k-i),aff(i),k-i) for i in range(k)])

    @cache
    def sub(k,i,a,b):
        if a==0:
            return [(b,1)] if i==0 and b>=2 else []
        s = q**(k-i)
        return [(v,h*G(k,i)) for v,h in (
            (b,1),(1,b*(s-1)),(0,(q+1-b)*(s-1)+(s-1)*(s-q)))
            if h and a+v>=2]

    @cache
    def line(k,a,b):
        terms = [(1,(1,),k+2),(b,aff(0),k+1)]
        for i in range(k+1):
            terms.append((a*G(k,i)*q**(k-i),aff(i),k+1-i))
            if i<k:
                terms.extend((c,line(i,a,v),k-i) for v,c in sub(k,i,a,b))
        return negJ(k+2,terms)

    @cache
    def high(d):
        return negJ(d,[(G(d,i),high(d-i),i) for i in range(1,d+1)],True)

    @cache
    def suffix(d,p):
        return negJ(d+3-p,[(G(d,i)*q**((3-p)*(d-i)),high(d-i),i+3-p)
                            for i in range(d+1)],True)

    @cache
    def calculate(r):
        m,n = r-3,r-1
        @cache
        def H(kind,a=0,b=0):
            if kind=='B': terms = [(1,(1,),suffix(m,0))]
            if kind=='T': terms = [(1,aff(0),suffix(m,1))]
            if kind=='F': terms = [(G(m,i)*q**(m-i),aff(i),suffix(m-i,1))
                                   for i in range(m+1)]
            if kind=='L': terms = [(c,line(i,a,v),suffix(m-i,2)) for i in range(m+1)
                                   for v,c in sub(m,i,a,b)]
            out = [0]*(r+1)
            for c,h,s in terms:
                for i,u in enumerate(h):
                    for j,v in enumerate(s):
                        out[i+j] += (-1)**r*c*u*v
            return tuple(out)
        def gamma(h):
            assert h[-1]==0 and h[:-1]==h[:-1][::-1]
            g = []
            for j in range(n//2+1):
                g.append(h[j]-sum(v*comb(n-2*i,j-i) for i,v in enumerate(g)))
            return tuple(g)
        L = lambda a,b:H('L',a,b)
        delta = lambda a,b,c,d:mix((1,L(a,b)),(-1,L(c,d)))
        V = [("base",gamma(mix((1,H('B')),(3,H('F')),(3,L(2,0)))))]
        def add(kind,slopes,seeds):
            for seed in seeds:
                hh = mix((1,H(kind)),*((1,slopes[i]) for i in seed))
                for j,s in enumerate(slopes):
                    V.append(((kind,seed,j),gamma(mix((1,hh),(q+1-len(seed),s)))))
        add('F',[L(0,0),L(2,0),delta(3,0,2,0)],[(1,1,1),(2,1),(2,2)])
        thin = [delta(0,1,0,0),delta(0,2,0,1),delta(0,3,0,2),
                delta(1,1,1,0),delta(1,2,1,1),delta(2,1,2,0)]
        add('T',thin,list(combinations_with_replacement((3,4),3))+[(5,j) for j in (3,4,5)])
        assert len(V)==52
        return V
    return calculate

def verts(q,r):
    V = generators(q)(r)
    if r==6:
        return [(name,(5*a,4*b,4*c)) for name,(a,b,c) in V]
    return V

def signval(g,a,b):
    # b^degree * g(-a/b), including nominal leading zeros.
    v,p = g[-1],1
    for h in g[-2::-1]:
        p *= b
        v = -a*v+h*p
    return v

def sep_proposal(r,qs):
    # Proposed separators are -(q-1)*s_j. Floating point only locates
    # search windows for the triangle; acceptance uses integer inequalities.
    samples = [(q,verts(q,r)) for q in qs]
    d = (r-1)//2
    roots = []
    for q,V in samples:
        for k,(name,g) in enumerate(V):
            if min(g[0],g[-1])<int(k==0):
                return None,('endpoint',q,name,g[0],g[-1])
        g = V[0][1]
        scales = [a*(-(q-1))**i for i,a in enumerate(g)]
        rr = np.roots([a/max(map(abs,scales)) for a in scales[::-1]])
        if any(abs(x.imag)>1.e-7 or x.real<=0 for x in rr):
            return None,('triangle proposal',q)
        roots.append(sorted(x.real for x in rr))
    out = []
    for j in range(d-1):
        lo,hi = max(v[j] for v in roots),min(v[j+1] for v in roots)
        def ok(z):
            return all((-1)**(j+1)*signval(g,(q-1)*z.numerator,z.denominator)>=int(k==0)
                       for q,V in samples for k,(_,g) in enumerate(V))
        vals = [Q(float(lo+(hi-lo)*i/256)).limit_denominator(10**6)
                for i in range(1,256)] if hi>lo else []
        good = [z for z in vals if ok(z)]
        if not good:
            return None,('window',j,lo,hi)
        mid = (good[0]+good[-1])/2
        for den in (1,2,3,4,5,6,8,12,16,24,32,64,256,10**6):
            z = mid.limit_denominator(den)
            if good[0]<=z<=good[-1] and ok(z):
                out.append(z)
                break
        else: out.append(good[len(good)//2])
    return tuple(out),None

def margins(r,q,sep):
    out = []
    for _,g in verts(q,r):
        out.extend([g[0],*((-1)**(j+1)*signval(g,(q-1)*s.numerator,s.denominator)
                           for j,s in enumerate(sep)),g[-1]])
    return tuple(out)

def newton(r,start,sep):
    # Degree <= binom(r,2)+1+d. In aff/line a rank-j child count has
    # degree <= j*(k-j) in a rank-k parent. Suffix splitting has the same
    # bound. Along a flag these degrees telescope against binom(k,2).
    # Insertion adds at most one power and evaluation at -(q-1)s at most d.
    d = (r-1)//2
    D = comb(r,2)+1+d
    vals = [margins(r,q,sep) for q in range(start,start+D+2)]
    mnbase = min(vals[0][:d+1])
    if mnbase<=0:
        return False,('base at start',mnbase)
    zeros,positive,smallest = 0,0,None
    for ix,seq in enumerate(zip(*vals)):
        a = list(seq)
        for k in range(D+1):
            x = a[0]
            if x<0:
                return False,('negative difference',verts(start,r)[ix//(d+1)][0],ix%(d+1),k,x)
            if x:
                positive += 1
                smallest = x if smallest is None else min(smallest,x)
            else:
                zeros += 1
            a = [u-v for u,v in zip(a[1:],a)]
        assert a==[0], ('degree bound',r,ix,a)
    return True,(D,positive,zeros,smallest,mnbase)

for r in range(6,13):
    allq = False
    for start in (2,8,32,128):
        samples = (start,max(2*start,32),4096)
        sep,why = sep_proposal(r,samples)
        if sep is None:
            print("proposal miss",r,start,why,flush=True)
            if why[0]=='endpoint' and why[1]==4096: break
            continue
        yes,info = newton(r,start,sep)
        print("Newton",r,"start",start,"separators/(q-1)",tuple(map(str,sep)),
              "certificate (D,#positive,#zero,min positive,min base) or obstacle",info,flush=True)
        if yes:
            small = []
            for q in range(2,start):
                s,why = sep_proposal(r,(q,))
                if s is None:
                    print("small unresolved",r,q,why,flush=True)
                    break
                small.append(tuple(map(str,s)))
            else:
                allq = True
                print("ALL INTEGER q>=2 CERTIFIED",r,"finite prefix",len(small),
                      "first/last prefix separators",small[:1],small[-1:],flush=True)
            break
    if not allq:
        print("not certified for every q at rank",r,flush=True)
```
