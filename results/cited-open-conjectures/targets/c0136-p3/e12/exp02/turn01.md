```python
from functools import cache
from fractions import Fraction as Q
from math import comb, factorial, prod
from collections import Counter
from time import monotonic

start = monotonic()
alphabet = (2, 6, 7, 11, 12, 16, 17)
unit = lambda d: 1 << (5*d)
pack = lambda ds: sum(map(unit, ds))
df = lambda d: prod(range(1, 2*d+2, 2))

@cache
def groups(s):
    if not s:
        return ()
    d = ((s & -s).bit_length()-1)//5
    c = (s >> (5*d)) & 31
    return ((d,c),) + groups(s-c*unit(d))

@cache
def info(s):
    gs = groups(s)
    return (sum(c for d,c in gs), sum((d-1)*c for d,c in gs),
            prod(factorial(d)**c for d,c in gs), prod(df(d)**c for d,c in gs))

@cache
def axis(d,c):
    return tuple((i*unit(d), comb(c,i)) for i in range(c+1))

def subs(s):
    out = [(0,1)]
    for d,c in groups(s):
        out = [(a+i,m*b) for i,b in axis(d,c) for a,m in out]
    return out

@cache
def coefficients(x,y):
    # Both factors have at least two zero insertions.
    return tuple((i+j,i,j,comb(i+j,i)*comb(x+y+2-3*(i+j),x+1-3*i))
                 for i in range((x+1)//3+1) for j in range((y+1)//3+1) if i+j)

@cache
def H(s):
    # Entry g is 24^g g! prod (2d+1)!! <tau_0^z tau_s>_g,
    # where z = 3 + weight(s) - 3g >= 1.
    n,w,fac,dbl = info(s)
    top = (w+2)//3
    if n <= 1:
        return (dbl,)*(top+1)
    t = [0]*(top+1)
    t[0] = factorial(w+n)//fac * dbl
    for a,m in subs(s):
        b = s-a
        if not a or a>b:
            continue
        ha,hb = H(a),H(b)
        if a!=b:
            m *= 2
        for g,i,j,k in coefficients(info(a)[1],info(b)[1]):
            t[g] += m*k*ha[i]*hb[j]
    # F_01 = u^2/2 + eps^2 u_xx/12, followed by dilaton.
    # The two empty-side terms from u|_{t=0}=x have been moved to the left.
    for g in range(1,top+1):
        t[g],r = divmod(t[g]+4*g*t[g-1], 2*(2*g+n-1))
        assert not r, (groups(s),g)
    return tuple(t)

@cache
def J(s,z):
    w = info(s)[1]
    g,r = divmod(w+3-z,3)
    if r or g<0:
        return Q(0)
    return Q(H(s)[g], 24**g*factorial(g)*info(s)[3])

@cache
def scaled(s):
    w = info(s)[1]
    h,r = divmod(w+2,3)
    assert not r and not h%2
    v = 5**(h//2)*J(s,1)
    assert v.denominator%5, (groups(s),h,v)
    return v.numerator*pow(v.denominator,-1,5)%5

def obstruction(s):
    totals = [0]*6
    terms = [0]*6
    for a,m in subs(s):
        w = info(a)[1]
        if w>34 or w%6!=4 or m%5==0:
            continue
        i = (w-4)//6  # h = 2,4,...,12
        v = scaled(a)
        if v:
            v = v*m*scaled(s-a)%5
            totals[i] += v
            terms[i] += int(v!=0)
    # h<12 includes its complementary orientation, cancelling the 1/2.
    totals[-1] *= 3
    return tuple(v%5 for v in totals),tuple(terms)

@cache
def u_squared(s):
    return sum((m*J(a,2)*J(s-a,2) for a,m in subs(s) if info(a)[1]%3==2),Q(0))

def complete(s):
    n,w,_,_ = info(s)
    g,r = divmod(w+3,3)
    assert not r
    cubic = mixed = square = Q(0)
    for a,m in subs(s):
        b = s-a
        u = J(a,2)
        if u:
            cubic += m*u*u_squared(b)
            mixed += m*u*J(b,4)
        ux = J(a,3)
        if ux:
            square += m*ux*J(b,3)
    # F_11 = u^3/3 + eps^2 (u u_xx/6 + u_x^2/24) + eps^4 u_xxxx/144.
    return (cubic/3+mixed/6+square/24+J(s,6)/144)/((2*g+n-2)*(2*g+n-1))

def strip(x):
    k = 0
    while x%5==0:
        x//=5
        k+=1
    return k,x

def certificate(s):
    I = complete(s)
    n,w,_,dbl = info(s)
    g = (w+3)//3
    C = 24**g*factorial(g)*dbl
    N = C*I
    assert N.denominator==1 and N>0
    vc,cu = strip(C)
    vn,nu = strip(N.numerator)
    return (vc,vn,nu%125,nu*pow(cu,-1,125)%125)

assert complete(pack((2,2,4,8)))==Q(27629,33177600)
R = pack((2,)*3+(6,)*3+(7,)*4+(11,17))
print("seed: paired residues h=2..12 and counts of nonzero multiset terms:",
      obstruction(R),flush=True)
for d in (0,2,6,7,11,17):
    s = R+unit(2) if not d else R-unit(d)+unit(d+1)
    print("seed pivot" if not d else f"seed join {d}",
          "(vC,vN,Nunit mod125,Iunit mod125)",certificate(s),flush=True)

def family(n):
    def generate(j,left,w,s):
        d = alphabet[j]
        if w < left*(d-1) or w>16*left:
            return
        if j==len(alphabet)-1:
            if w==16*left:
                yield s+left*unit(d)
            return
        for c in range(left+1):
            yield from generate(j+1,left-c,w-c*(d-1),s+c*unit(d))
    return list(generate(0,n,68,0))

for n in (12,17):
    seq = family(n)
    counts,types = Counter(),Counter()
    example = None
    print("family",n,"size",len(seq),flush=True)
    for i,s in enumerate(seq):
        if monotonic()-start>250:
            print("time stop before index",i,flush=True)
            break
        v,k = obstruction(s)
        o = sum(v)%5
        counts[o]+=1
        types[(any(k),any(v))]+=1
        if any(v) and example is None:
            example = (groups(s),v,k)
        if o:
            print("TRIGGER",groups(s),v,k,flush=True)
            for d in (0,)+tuple(d for d,c in groups(s)):
                obj = s+unit(2) if not d else s-unit(d)+unit(d+1)
                cert = certificate(obj)
                print("complete",groups(obj),cert,flush=True)
                if cert[1]-cert[0]<-12:
                    break
            break
    print("residue histogram",dict(counts),"nonzero terms/nonzero genus bins",dict(types),
          "first nonzero-bin example",example,"seconds",round(monotonic()-start,1),flush=True)
    if any(k for k in counts if k):
        break
```
