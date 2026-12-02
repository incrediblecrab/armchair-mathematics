```python
from functools import lru_cache as cache0
from itertools import product
from math import comb
from fractions import Fraction
from time import monotonic

cache = cache0(None)
X = 1 << 220
U = [(X**(i+1)-1)//(X-1) for i in range(14)]
negA = [(-1)**(i+1)*U[i] for i in range(14)]
FB = [1]
for r in range(1,13):
    FB.append(sum(comb(r,d)*FB[d]*negA[r-d] for d in range(r)))

def extra(c):
    return c[1] + 2*c[2]

def wt(c):
    return c[0] + 2*c[1] + 3*c[2]

def sub(c,v):
    return tuple(x-y for x,y in zip(c,v))

def mult(c,v):
    return comb(c[0],v[0])*comb(c[1],v[1])*comb(c[2],v[2])

@cache
def types(k):
    return tuple((i,j,k-i-j) for i in range(k+1) for j in range(k-i+1))

@cache
def partial(a,b,c,f):
    # (1+2z)^a (1+3z+3z^2)^b (1+3z)^c (1+z)^f, through degree 12.
    if a:
        prev, s, t = partial(a-1,b,c,f), 2, 0
    elif b:
        prev, s, t = partial(a,b-1,c,f), 3, 3
    elif c:
        prev, s, t = partial(a,b,c-1,f), 3, 0
    elif f:
        prev, s, t = partial(a,b,c,f-1), 1, 0
    else:
        return (1,)
    p = list(prev) + [0]*min(13-len(prev), 2 if t else 1)
    for i,x in enumerate(prev):
        if i+1<len(p): p[i+1] += s*x
        if t and i+2<len(p): p[i+2] += t*x
    return tuple(p)

@cache
def circ(q,b):
    # F=(A^-1)_{0,1} for one q-element circuit plus b coloops.
    r = q-1+b
    ans = sum(comb(q,j)*comb(b,i)*FB[j+i]*negA[r-j-i]
              for j in range(q-1) for i in range(b+1))
    return ans + sum(comb(b,i)*circ(q,i)*negA[b-i] for i in range(b))

@cache
def baseline_F(k,c,b):
    r = min(k,sum(c))+extra(c)+b
    if sum(c)<=k:
        return FB[r]
    return sum(a*negA[r-i] for i,a in enumerate(baseline_layers(k,c,b,r-1)))

def baseline_layers(k,c,b,lim):
    T = [0]*(lim+1)
    # I nonspanning: every partial class is allowed to be one short.
    for j in range(k):
        for v in types(j):
            o = sub(c,v)
            d = wt(v)
            if min(o)<0 or d>lim: continue
            count = mult(c,v)
            for i,p in enumerate(partial(o[1],o[2],0,b)[:lim-d+1]):
                T[d+i] += count*p*FB[d+i]
    # I spanning: every outside class is at least two short.
    for i2 in range(min(c[1],lim-k)+1):
        for i3 in range(min(c[2],(lim-k-i2)//2)+1):
            v = (c[0],i2,i3)
            if sum(v)<k: continue
            d = k + extra(v)
            count = mult(c,v)
            for i,p in enumerate(partial(0,0,c[2]-i3,b)[:lim-d+1]):
                T[d+i] += count*p*baseline_F(k,v,i)
    return T

@cache
def diff_F(q,o,b):
    # o is nonempty; an outside singleton count compresses to its presence bit.
    r = q+extra(o)+b
    return sum(a*negA[r-i] for i,a in enumerate(diff_layers(q,o,b,r-1)))

@cache
def diff_layers(q,o,b,lim):
    T = [0]*(lim+1)
    if q-1>lim: return tuple(T)
    # I=block minus one: lose q choices of a missing expanded element.
    # I=block: add a circuit restriction instead of the independent core.
    for i,p in enumerate(partial(o[1],o[2],0,b)[:lim-q+2]):
        d = q-1+i
        T[d] += p*(circ(q,i)-q*FB[d])
    if not o[0] and q<=lim:
        for i,p in enumerate(partial(0,0,o[2],b)[:lim-q+1]):
            T[q+i] -= p*FB[q+i]
    # I properly contains the block: only the lower-interval F changes.
    for i2 in range(min(o[1],lim-q)+1):
        for i3 in range(min(o[2],(lim-q-i2)//2)+1):
            v = (o[0],i2,i3)
            if not any(v): continue
            d = q+extra(v)
            count = comb(o[1],i2)*comb(o[2],i3)
            for i,p in enumerate(partial(0,0,o[2]-i3,b)[:lim-d+1]):
                T[d+i] += count*p*diff_F(q,v,i)
    return tuple(T)

def gamma(T,R):
    z = sum(T[d]*(-1)**(R-d+1)*U[R-d-1] for d in range(R))
    H = []
    for _ in range(R):
        h = (z+X//2)%X-X//2
        H.append(h)
        z = (z-h)//X
    assert z==0 and H==H[::-1]
    g = []
    for j in range((R-1)//2+1):
        g.append(H[j]-sum(g[i]*comb(R-1-2*i,j-i) for i in range(j)))
    return tuple(g)

@cache
def delta(q,o,R):
    return gamma(diff_layers(q,o,0,R-1),R)

def correction(c,h,R):
    o = sub(c,h)
    return delta(wt(h),(int(o[0]>0),o[1],o[2]),R)

# Validate this compressed inversion against the independently enumerated
# labeled two-block flats from turn 1, including two distinct block types.
for k,R,hs,want in [
    (3,12,((1,1,1),(1,0,2)),(171,491865,41664991,541432524,1457692750,646407621)),
    (4,13,((1,1,2),(1,0,3)),(63,418350,60025961,1262698171,5887909787,5858034799,597712721))]:
    c = (1,1,4)
    base = gamma(baseline_layers(k,c,0,R-1),R)
    got = tuple(map(sum,zip(base,*(correction(c,h,R) for h in hs))))
    assert got==want,(got,want)
    print("labeled two-block check",k,R,got,flush=True)

# Try fixed separators for *every* block packing, not just optimized examples.
raw = {
    9: ("-1/72","-1/6","-4/3"),
    10: ("-1/140","-1/11","-1/2"),
    11: ("-1/260","-1/19","-2/7","-2"),
    12: ("-1/485","-1/30","-1/6","-4/5"),
    13: ("-1/900","-1/48","-1/9","-5/12","-8/3"),
}
@cache
def signs_at_cuts(g,R):
    out = [g[0]]
    d = len(g)-1
    for j,t in enumerate(map(Fraction,raw[R]),1):
        a,b = t.as_integer_ratio()
        out.append((-1)**j*sum(x*a**i*b**(d-i) for i,x in enumerate(g)))
    return tuple(out+[g[-1]])

passed = {}; failed = {}; worst = {}
first_fail = []
start = monotonic()
for n in range(4,31):
    for k in (3,4):
        if k>=n: continue
        faces = types(k-1)
        for c in types(n):
            hi = min(13,k+extra(c))
            if hi<9: continue
            T = baseline_layers(k,c,0,hi-1)
            blocks = [h for h in types(k) if min(sub(c,h))>=0]
            below = {h:[f for f in faces if min(sub(h,f))>=0] for h in blocks}
            facecount = {f:mult(c,f) for f in faces if min(sub(c,f))>=0}
            for R in range(9,hi+1):
                key = (k,R)
                vals = signs_at_cuts(gamma(T,R),R)
                cost = {f:[0]*len(vals) for f in facecount}
                for h in blocks:
                    w = signs_at_cuts(correction(c,h,R),R)
                    for f in below[h]:
                        dest = cost[f]
                        for j,x in enumerate(w):
                            if -x>dest[j]: dest[j] = -x
                # Charge each selected block's negative contribution equally
                # to its k faces; each labeled face is used at most once.
                lo = [k*v-sum(facecount[f]*a[j] for f,a in cost.items())
                      for j,v in enumerate(vals)]
                if min(lo)>0:
                    passed[key] = passed.get(key,0)+1
                    for j,(a,b) in enumerate(zip(lo,vals)):
                        if key not in worst or a*worst[key][1]<k*b*worst[key][0]:
                            worst[key] = (a,k*b,c,j)
                else:
                    failed[key] = failed.get(key,0)+1
                    if len(first_fail)<8:
                        first_fail.append((key,c,[i for i,x in enumerate(lo) if x<=0]))
    if n in (6,12,18,24,30) or monotonic()-start>210:
        print("through n =",n,"certified tuples",sum(passed.values()),
              "not certified",sum(failed.values()),"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>210:
        break
print("certified by (k,R):",sorted(passed.items()))
print("not certified:",sorted(failed.items()),"examples:",first_fail)
for key,(a,b,c,j) in sorted(worst.items()):
    print("least certified fractional margin",key,str(Fraction(a,b)),"counts",c,"cut index",j)
```
