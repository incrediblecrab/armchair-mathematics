```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, log2

# n is the size AFTER extension. Reuse dual-flat interval computations
# across deletions and sizes: the restriction of a nested matroid to a
# subset depends only on the subset's three block counts.
cases = {
    2: (12,13,14,18,22,30,38,46,54,60),
    3: (23,24,26,29,30,38,46,54,60),
    4: (38,39,42,50,54,60),
    5: (57,58,60),
}
limit = max(map(max,cases.values()))
bits = factorial(limit).bit_length()+limit+2
B = 1 << bits
C = [[comb(i,j) for j in range(i+1)] for i in range(limit+1)]

def rank(i,j,k):
    return min(i+j+k, 2+j+k, 3+k, 4)

@cache
def cell(i,j,k):
    # Return signed packed H, then two partial binomial transforms over
    # axis k and over axes (j,k). The second transform includes B^(|U|-nu(V)).
    # This evaluates DH*=V with O(i+j+k), not O(ijk), predecessors per cell.
    s = rank(i,j,k)
    d = i+j+k-s
    c0 = c1 = b0 = b1 = 0
    for v in range(k):
        w = C[k][v]*cell(i,j,v)[0]
        c0 += w
        c1 += w << (bits*(k-v+rank(i,j,v)))
    for v in range(j):
        a,b = cell(i,v,k)[1:3]
        b0 += C[j][v]*a
        b1 += (C[j][v]*b) << (bits*(j-v))
    if i+j+k == 0:
        w = 1
    elif ((i and rank(i-1,j,k)!=s) or (j and rank(i,j-1,k)!=s)
          or (k and rank(i,j,k-1)!=s)):
        w = 0
    else:
        z0,z1 = b0+c0,b1+c1
        for v in range(i):
            a,b = cell(v,j,k)[3:]
            z0 += C[i][v]*a
            z1 += (C[i][v]*b) << (bits*(i-v))
        # w(U)=(-1)^nu(U) H_U(B). Binomial multiplicities count
        # strict cyclic subsets V of U, i.e. strict dual superflats.
        num = (z1 >> (bits*(s-1)))-z0
        v,rem = divmod(num,B-1)
        assert not rem
        w = (1 << (bits*d))-v
    c0 += w
    c1 += w << (bits*s)
    return w,c0,c1,b0+c0,b1+c1

def gamma(h):
    assert h==h[::-1]
    d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return tuple(g)

@cache
def nested(n,l,p):
    i,j,k=l,p-l,n-p
    r=n-4
    while i and rank(i-1,j,k)<rank(i,j,k): i-=1
    while j and rank(i,j-1,k)<rank(i,j,k): j-=1
    while k and rank(i,j,k-1)<rank(i,j,k): k-=1
    assert i+j+k-rank(i,j,k)==r
    h=(-1)**r*cell(i,j,k)[0]; a=[]
    for _ in range(r):
        a.append(h&(B-1)); h >>= bits
    assert h==0
    return gamma(a)

@cache
def weight(n,l,p):
    # The planes of the nested matroid are P, the n-p planes L+z,
    # and ordinary three-point planes. Count actual line-plane incidences.
    inc=Counter()
    inc[l,p]+=1
    inc[2,p]+=comb(p,2)-comb(l,2)
    inc[l,l+1]+=n-p
    inc[2,l+1]+=l*(n-p)
    inc[2,3]+=3*(comb(n,3)-comb(p,3)-(n-p)*comb(l,2))
    a=list(nested(n,l,p))
    for (i,j),m in inc.items():
        if m and (i,j)!=(l,p):
            assert i<=l and j<=p
            for t,v in enumerate(weight(n,i,j)): a[t]-=m*v
    return tuple(Q(v,inc[l,p]) for v in a)

def polynomial(n,inc):
    g=[Q(0)]*((n-5)//2+1)
    for (l,p),m in inc.items():
        if m:
            for i,v in enumerate(weight(n,l,p)): g[i]+=v*m
    assert all(v.denominator==1 for v in g)
    return tuple(map(int,g))

def cleared(g,t):
    if t is None: return (-1)**(len(g)-1)*g[-1]
    a,b=t.as_integer_ratio()
    assert b==1<<(b.bit_length()-1)
    shift=b.bit_length()-1; z=g[-1]
    for j,c in enumerate(reversed(g[:-1]),1):
        z=z*a+(c<<(shift*j))
    return z

@cache
def cuts(n):
    g=nested(n,2,3); deg=len(g)-1
    # Locate all uniform sign changes on a dyadic mesh; the exact degree
    # certifies that none were missed, even without a root-isolation library.
    for scale in (4,16,64,256):
        roots=[]; last=Q(0); previous=1
        for e in range(-2*n-4,2*n+5):
            step=Q(2)**e/scale
            for j in range(scale,2*scale):
                t=-j*step; z=cleared(g,t)
                if z==0: continue
                sign=1 if z>0 else -1
                if sign!=previous:
                    lo,hi=t,last
                    for _ in range(10):
                        mid=(hi+lo)/2; v=cleared(g,mid)
                        if not v: lo=hi=mid; break
                        if (v>0)==(z>0): lo=mid
                        else: hi=mid
                    roots.append((lo,hi))
                previous,last=sign,t
            if len(roots)==deg: break
        if len(roots)==deg: break
    assert len(roots)==deg
    out=[Q(0)]
    for (lo,hi),(lo2,hi2) in zip(roots,roots[1:]):
        z=-Q(2)**round((log2(float(-(lo+hi)/2))+log2(float(-(lo2+hi2)/2)))/2)
        out.append(z if hi2<z<lo else (hi2+lo)/2)
    out.append(None)
    assert all((-1)**i*cleared(g,t)>0 for i,t in enumerate(out))
    return tuple(out)

def extension_inc(q,n,full):
    # Two full affine F_q^2 layers. The common support R has their q+1
    # rational directions plus f generic directions over F_q(T).
    m=q*q; s=n-1-2*m; f=s-q-1
    assert f>=0
    joins=m if full else 1
    a=q if full else 1  # selected affine cosets per rational direction
    inc=Counter()
    inc[s,s+m]+=2
    inc[q+1,s+m]+=2*q*(q+1)
    inc[2,s+m]+=2*f*m
    def mixed(width,total,selected,hits):
        # Before extension a mixed plane contains two coset lines and
        # width^2 binary cross joins. A selected plane gains the point e;
        # precisely its hits disjoint joins gain e as well.
        t=2*width+1
        inc[width+1,t]+=2*(total-selected)
        inc[2,t]+=width**2*(total-selected)
        inc[width+1,t+1]+=2*selected
        inc[3,t+1]+=hits*selected
        inc[2,t+1]+=(width**2-hits+t-2*hits)*selected
    mixed(q,(q+1)*q*q,(q+1)*a,a)
    mixed(1,f*m*m,f*joins,1)
    def newplane(l,count):
        inc[l,l+1]+=count
        inc[2,l+1]+=l*count
    newplane(s,1)
    newplane(q+1,2*(q+1)*(q-a))
    newplane(2,2*f*(m-joins))
    newplane(2,0 if full else (m-1)*(m-q))
    # With one join the optional planes are generic-direction triangles.
    # Their edges form K_(m-1,m-1) minus the q+1 equal-direction blocks.
    # Each color is a matching, hence y<=b. The graph is (m-q)-regular
    # bipartite: prefixes of a 1-factorization realize every y from 0 to b.
    b=(m-1)*min(f,m-q)
    return inc,b

g0=polynomial(12,extension_inc(2,12,False)[0])
g1=polynomial(12,extension_inc(2,12,True)[0])
assert (g0,g1)==((177,25772,232157,225823),(156,21578,188549,179653))
assert polynomial(22,extension_inc(2,22,True)[0])[-1]==6735013573636575

totals=Counter(); weakest=None
for q,ns in cases.items():
    for n in ns:
        c,b=extension_inc(q,n,False)
        gs=polynomial(n,c)
        gm=polynomial(n,extension_inc(q,n,True)[0])
        change=polynomial(n,{(2,3):-12,(2,4):6}) if b else (0,)*len(gs)
        ts=cuts(n); unit=nested(n,2,3)
        den=[cleared(unit,t) for t in ts]
        def ratios(g):
            return tuple(Q(cleared(g,t),v) for t,v in zip(ts,den))
        principal,delta,matching=map(ratios,(gs,change,gm))
        sat=tuple(x+b*y for x,y in zip(principal,delta))
        row=min((z,i,j) for i in range(b+2)
                for j,z in enumerate(matching if i==b+1 else
                    tuple(x+i*y for x,y in zip(principal,delta))))
        z,i,j=row
        print("q,n",q,n,"range",b,"min",str(z),"case",("full" if i>b else i),
              "cut",str(ts[j]),"cells",cell.cache_info().currsize,flush=True)
        if z<=0:
            failed=gm if i>b else tuple(x+i*y for x,y in zip(gs,change))
            print("FAILED SEPARATOR ONLY",q,n,i,j,failed,flush=True)
            raise SystemExit
        if weakest is None or z<weakest[0]: weakest=(z,q,n,i,b,j,ts[j])
        totals["deletions"]+=1; totals["profiles"]+=b+2
        totals["strict signs"]+=(b+2)*len(ts)
        totals["comparisons"]+=len(ts)
        totals["full below principal"]+=sum(a<c for a,c in zip(matching,principal))
        totals["full below saturated"]+=sum(a<c for a,c in zip(matching,sat))
        if b:
            totals["optional comparisons"]+=len(ts)
            totals["each optional plane lowers"]+=sum(a<0 for a in delta)
    print("cumulative",dict(totals),"weakest",weakest,flush=True)
    cell.cache_clear()
```
