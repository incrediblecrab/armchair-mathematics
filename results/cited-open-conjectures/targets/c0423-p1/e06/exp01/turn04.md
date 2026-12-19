```python
from collections import Counter, defaultdict
from functools import cache
from math import gcd, isqrt
from sympy import primerange

# |D|: reduced form [A,B,C] and columns of its plane identity.
planes = {
 3:((1,1,1),(0,1,-1),(1,0,-1)),
 4:((1,0,1),(1,-1,0),(1,1,0)),
 51:((1,1,13),(0,1,-1),(5,0,-1)),
 67:((1,1,17),(-1,1,0),(-4,-3,3)),
 88:((1,0,22),(0,1,-1),(6,-2,-2)),
 123:((1,1,31),(1,-1,0),(-5,-6,1)),
 132:((1,0,33),(0,1,-1),(8,-1,-1)),
 163:((1,1,41),(0,1,-1),(9,0,-1)),
 187:((1,1,47),(-1,1,0),(-7,-6,3)),
 228:((1,0,57),(1,-1,0),(7,7,-4)),
 267:((1,1,67),(1,-1,0),(-6,-7,7)),
 408:((1,0,102),(0,1,-1),(14,-2,-2)),
 483:((7,7,19),(3,-2,1),(5,3,-2)),
 532:((7,0,19),(3,1,-2),(-3,5,-2)),
 708:((1,0,177),(1,-1,0),(13,13,-4)),
 1092:((13,0,21),(4,3,-1),(4,-5,1)),
 1428:((19,4,19),(3,-5,2),(-5,-3,2)),
 1848:((3,0,154),(2,1,-1),(10,-12,8))}
active = {1:(4,67,88,163,187), 7:(187,532),
          3:(3,51,123,132,228,267,408,708), 21:(3,132,483,1092,1428,1848)}
bit = {d:1<<i for i,d in enumerate(planes)}

def chi(u,q):
    z = pow(u%q,(q-1)//2,q)
    return 0 if z==0 else (1 if z==1 else -1)

R8, local = {}, {}
for d,((a,b,c),u,v) in planes.items():
    assert sum(i*i for i in u)==2*a and sum(i*j for i,j in zip(u,v))==b
    assert sum(j*j for j in v)==2*c and 4*a*c-b*b==d
    R8[d] = {(a*x*x+b*x*y+c*y*y)%8 for x in range(8) for y in range(8)}
    local[d] = []
    for q in primerange(3,d+1):
        if d%q==0:
            e = a if a%q else c
            assert e%q and d%(q*q)
            local[d].append((q,chi(e,q),chi(e*(d//q),q)))

@cache
def splits(d,q):
    return chi(-d,q)==1

def genus_test(d,m,factors):
    if m%8 not in R8[d]:
        return False
    for q,s,t in local[d]:
        if (chi(m,q)!=s if m%q else chi(m//q,q)!=t):
            return False
    return all(d%q==0 or splits(d,q) for q in factors)

def direct_window(n0,n1):
    # No factorization, class-group or local criterion used here.
    mask = [0]*(n1-n0+1)
    lo,hi = 10*n0+1,10*n1+1
    for d,((a,b,c),_,__) in planes.items():
        foura = 4*a
        for y in range(isqrt(foura*hi//d)+1):
            t = d*y*y
            lb,ub = foura*lo-t,foura*hi-t
            start = isqrt(lb-1)+1 if lb>0 else 0
            end = isqrt(ub)
            # If T=|2Ax+By|, then T = +/- By mod 2A.
            for r in {b*y%(2*a),-b*y%(2*a)}:
                for T in range(start+(r-start)%(2*a),end+1,2*a):
                    m,rem = divmod(T*T+t,foura)
                    assert rem==0
                    if m%10==1:
                        mask[(m-1)//10-n0] |= bit[d]
    return mask

def factors_window(n0,n1):
    rem = [10*n+1 for n in range(n0,n1+1)]
    fs = [[] for _ in rem]
    for q in primerange(3,isqrt(rem[-1])+1):
        if q==5:
            continue
        i0 = (-pow(10,-1,q)-n0)%q
        for i in range(i0,len(fs),q):
            while rem[i]%q==0:
                fs[i].append(q)
                rem[i]//=q
    for i,r in enumerate(rem):
        if r!=1:
            fs[i].append(r)
    return fs

def reconstruct(d,n):
    m = 10*n+1
    (a,b,c),u,v = planes[d]
    for y in range(isqrt(4*a*m//d)+1):
        t = 4*a*m-d*y*y
        s = isqrt(t)
        if s*s!=t:
            continue
        for k in (s,-s):
            x,r = divmod(k-b*y,2*a)
            if r:
                continue
            V = [x*i+y*j for i,j in zip(u,v)]
            assert sum(i*i for i in V)==2*m
            uv = [i if i%5==1 else -i for i in V if i%5]
            w, = [i//5 for i in V if i%5==0]
            if uv[0]%2==0:
                uv.reverse()
            U,W = uv
            X,Y,Z = (U-1)//10,(W+5*w-1)//10,(W-5*w-1)//10
            assert X*(5*X+1)+Y*(5*Y+1)//2+Z*(5*Z+1)//2==n
            return (x,y),tuple(V),(X,Y,Z)
    raise AssertionError((d,n))

# First interval checks ramification and endpoints; the other two start
# strictly beyond the corresponding baseline cutoff in the research log.
examples = {}
for n0,n1,branches in [(2,100000,(1,2)),
                       (1000001,1100000,(1,)),
                       (100000001,100100000,(2,))]:
    mask = direct_window(n0,n1)
    fs = factors_window(n0,n1)
    stats, only, ram = defaultdict(Counter), Counter(), Counter()
    for i,f in enumerate(fs):
        n = n0+i
        if n%3 not in branches or n%7 not in (0,1,2,5) or len(set(f))!=len(f):
            continue
        m = 10*n+1
        h = gcd(21,m)
        ds = [d for d in active[h] if genus_test(d,m,f)]
        assert sum(bit[d] for d in ds)==mask[i], (n,ds,mask[i])
        k = sum(21%q!=0 for q in f)
        stats[h,k][bool(ds)] += 1
        if len(ds)==1:
            d, = ds
            only[d]+=1
            if any(d%q==0 and 21%q!=0 for q in f):
                ram[d]+=1
            if n0>100000 and k>=2:
                key = (h,d)
                examples.setdefault(key,(n,tuple(f)))
    print("inclusive n window",n0,n1,"n mod 3",branches)
    print("(h,omega(m/h)): covered/eligible",
          {key:(z[True],sum(z.values())) for key,z in sorted(stats.items())})
    print("exclusive counts by |D|:",sorted(only.items()),
          "; of these with ramified factor outside 21:",sorted(ram.items()))

print("Exclusive composite-cofactor examples beyond baseline:")
for (h,d),(n,f) in sorted(examples.items()):
    print("h,d,n,factors(m),binary params,three-square vector,P params:",
          h,d,n,f,*reconstruct(d,n))
```
