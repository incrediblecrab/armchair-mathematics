```python
from math import comb
from fractions import Fraction as Q
from functools import cache
from time import monotonic

# Compute the shifted coefficient blocks once per rank. A chain has a
# last partial transversal followed, if nonempty, by a chain of whole legs.
def add(terms):
    out = [0]
    for n,p in terms:
        if len(p)>len(out):
            out.extend([0]*(len(p)-len(out)))
        for j,c in enumerate(p):
            out[j] += n*c
    while len(out)>1 and out[-1]==0:
        out.pop()
    return tuple(out)

def times(p,q):
    out = [0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            out[i+j] += a*b
    return tuple(out)

@cache
def w(g,last=False):
    n = g-last
    return tuple((-1)**(g+1+j)*comb(n-j,j) for j in range(n//2+1))

@cache
def B(j):
    return add((comb(j,i),times(B(i),w(j-i))) for i in range(j)) if j else (1,)

@cache
def whole(g):
    return add([(1,w(g-1,True))]+[
        (comb(g,h),times(w(g-h),whole(h))) for h in range(2,g)])

@cache
def up(g):
    return add([(1,w(g,True))]+[
        (comb(g,h),times(w(g-h+1),whole(h))) for h in range(2,g+1)])

def blocks(r):
    c = [times(B(j),up(r-j)) for j in range(r)]
    c[0] = add([(1,c[0]),(-1,whole(r))])
    delta = add([(-r,B(r-1))]+[
        (comb(r,j),times(B(j),w(r-1-j))) for j in range(r-1)])
    ps = []
    for i in range(r):
        T = add((comb(r-i,j-i)<<(j-i),c[j]) for j in range(i,r))
        U = add([(r,T),((r-i)<<(r-i-1),delta)])
        ps.extend([T,U])
    idx = [0,1,2*r-2,2*r-1]+list(range(2,2*r-2))
    return [ps[i] for i in idx]

# All sign decisions, including those in root isolation, are integer
# evaluations. Dyadic arguments avoid rational-arithmetic swell.
def val(p,x):
    a,e = x.numerator,x.denominator.bit_length()-1
    assert x.denominator == 1<<e
    v = p[-1]
    shift = 0
    for i in range(len(p)-2,-1,-1):
        shift += e
        v = v*a+(p[i]<<shift)
    return v

def grid(r,density):
    for h in range(2*r.bit_length()+1,-r-6,-1):
        scale = Q(2)**h/density
        for j in range(2*density-1,density-1,-1):
            yield -j*scale

def exact_brackets(p,r):
    for density in (4,16,64,256):
        out = []
        prev = None
        for x in grid(r,density):
            fx = val(p,x)
            if not fx:
                continue
            if prev is not None and (fx>0)!=(fv>0):
                out.append((prev,x,fv>0))
            prev,fv = x,fx
        if len(out)==len(p)-1:
            return out
    return None

def common(ps,x,want):
    return all(want*val(p,x)>0 for p in ps)

def boolean_interlacer(r,ps):
    # Does the single rank-dependent polynomial gamma(F^*_{B_{r-2}})
    # separate every shifted block? This would replace an arbitrary grid
    # by a standard Boolean polynomial independent of the leg sizes.
    d = (r-1)//2
    sep = B(r-2)
    bounds = exact_brackets(sep,r)
    if bounds is None:
        return False
    for i,(l,h,lpos) in enumerate(bounds):
        sgn = (-1)**(len(bounds)-i)
        for step in range(36):
            if step in (0,3,8,16,35) and common(ps,l,sgn) and common(ps,h,sgn):
                break
            c = (l+h)/2
            f = val(sep,c)
            if not f:
                if not common(ps,c,sgn):
                    return False
                break
            if (f>0)==lpos:
                l = c
            else:
                h = c
            if step==8 and any(sgn*val(p,l)<0 and sgn*val(p,h)<0 for p in ps):
                return False  # do not claim a certificate from these brackets
        else:
            return False
    return True

def free_separators(r,ps):
    d = (r-1)//2
    for n in (4,8,16,32,64):
        ans = []
        want = (-1)**(d-1)
        for x in grid(r,n):
            if common(ps,x,want):
                ans.append(x)
                want = -want
                if len(ans)==d-1:
                    return ans
    return None

start = monotonic()
canonical,other,miss = [],[],[]
for r in range(9,129):
    ps = blocks(r)
    d = (r-1)//2
    assert all(len(p)==d+1 and p[-1]>0 and p[0]>0 for p in ps)
    if boolean_interlacer(r,ps):
        canonical.append(r)
    else:
        sep = free_separators(r,ps)
        if sep is None:
            miss.append(r)
            print("unresolved rank",r,flush=True)
        else:
            other.append(r)
            if r in (65,96,128):
                print("rank",r,"free separators:",','.join(map(str,sep)),flush=True)
    if r in (16,32,64,96,128):
        print("through",r,"Boolean interlacer certificates",len(canonical),
              "free certificates",len(other),"unresolved",miss,flush=True)
    if monotonic()-start > 225:
        break
print("Boolean interlacer ranks:",canonical)
print("alternative certificate ranks:",other)
print("unresolved ranks attempted:",miss)
```
