```python
from math import comb
from fractions import Fraction
from functools import cache

# Add w * p(x) * (1 + ... + x^(length-1)) to out.
def add_interval(out, p, length, w):
    if not w:
        return
    acc = 0
    for i in range(len(p) + length - 1):
        if i < len(p):
            acc += p[i]
        if i >= length:
            acc -= p[i-length]
        out[i] += w * acc

# Bottom row of Q^-1 on a Boolean interval.
@cache
def boolean(h):
    if h == 0:
        return (1,)
    f = [0] * (h+1)
    for v in range(h):
        g = h-v
        add_interval(f, boolean(v), g+1, (-1)**(g+1) * comb(h,v))
    return tuple(f)

def to_gamma(h):
    d = len(h)-1
    assert h == h[::-1]
    rem = list(h)
    out = []
    for k in range(d//2+1):
        a = rem[k]
        out.append(a)
        for t in range(d-2*k+1):
            rem[k+t] -= a*comb(d-2*k,t)
    assert not any(rem)
    return tuple(out)

@cache
def gamma(n, r, s=None, k=None):
    # Proper flats with incomplete capped part are Boolean. With complete
    # capped part and b outside points their lower interval is U(k,s) x B_b.
    def incomplete_counts(b):
        if s is None:
            return [comb(n,h) for h in range(r)]
        c = [0]*r
        for a in range(k):
            for j in range(min(b,r-1-a)+1):
                c[a+j] += comb(s,a)*comb(b,j)
        return c

    full = []
    if s is not None:
        assert 0 < k < s and r-k <= n-s
        for b in range(r-k):
            t = k+b
            f = [0]*(t+1)
            for h,w in enumerate(incomplete_counts(b)[:t]):
                g = t-h
                add_interval(f, boolean(h), g+1, (-1)**(g+1)*w)
            for j,p in enumerate(full):
                g = b-j
                add_interval(f, p, g+1, (-1)**(g+1)*comb(b,j))
            full.append(tuple(f))

    # F=Q^-1, H*=F C. Eliminating F_top using FQ=delta
    # leaves (C_g-Q_g)=(-1)^(g+1)*(1+...+x^(g-1)) at proper flats.
    hstar = [0]*r
    for h,w in enumerate(incomplete_counts(n-s if s is not None else n)):
        g = r-h
        add_interval(hstar, boolean(h), g, (-1)**(g+1)*w)
    for b,p in enumerate(full):
        g = r-k-b
        add_interval(hstar, p, g, (-1)**(g+1)*comb(n-s,b))
    return to_gamma(hstar)

def profile(q,m,dual):
    n = q*q+m
    r = n-5 if dual else 5
    def single(s,k):
        return gamma(n,r,n-s,r-s+k) if dual else gamma(n,r,s,k)
    u = gamma(n,r)
    A = single(m,2)
    L = tuple(v-w for v,w in zip(single(q,3),u))
    P = tuple(v-w for v,w in zip(single(q+1,4),u))
    return A,L,P

def at(A,L,P,i,j):
    return tuple(a+i*l+j*p for a,l,p in zip(A,L,P))

# Exact sign of Gamma(-u/2^v), evaluated after clearing denominators.
def sign_at(p,u,v):
    a = p[-1]
    sh = 0
    for c in reversed(p[:-1]):
        sh += v
        a = (c << sh) - u*a
    return (a>0)-(a<0)

def common_cuts(corners):
    d = len(corners[0])-1
    assert all(len(p)==d+1 and p[0]>0 and p[-1]>0 for p in corners)
    lo = min(p[0].bit_length()-p[1].bit_length() for p in corners)-4
    hi = max(p[-2].bit_length()-p[-1].bit_length() for p in corners)+4
    for prec in (3,5,7):
        den = 1 << prec
        cuts = []
        wanted = -1
        for e in range(lo,hi+1):
            for j in range(den):
                v = max(0,prec-e)
                u = (den+j) << max(0,e-prec)
                if all(sign_at(p,u,v)==wanted for p in corners):
                    cuts.append((u,v))
                    wanted = -wanted
                    if len(cuts)==d-1:
                        return prec,cuts
    return None

assert gamma(4,3) == (3,5)
total = 0
closest = None
uncertified = []
for q in (4,5,7):
    I,J = q*(q+1),q*q*(q-1)
    for m in (3,q,q*q,2*q*q):
        total += (I+1)*(J+1)
        A,L,P = profile(q,m,False)
        best = None
        for i in range(I+1):
            for j in range(J+1):
                a,b,c = at(A,L,P,i,j)
                assert min(a,b,c)>0
                D = b*b-4*a*c
                if best is None or D<best[0]:
                    best = D,i,j,(a,b,c)
                if closest is None or b*b*closest[1]<closest[0]*a*c:
                    closest = b*b,a*c,(q,m,i,j),(a,b,c)
        print("primal",q,m,"minD/i/j/Gamma",best,flush=True)
        if (q,m)==(4,3):
            print("smallest primal A,L,P",A,L,P)
        A,L,P = profile(q,m,True)
        corners = [at(A,L,P,i,j) for i in (0,I) for j in (0,J)]
        cert = common_cuts(corners)
        if cert is None:
            uncertified.append((q,m))
            print("dual needs individual tests",q,m,flush=True)
        else:
            prec,cuts = cert
            print("dual",q,m,"rank",q*q+m-5,"degree",len(A)-1,
                  "finite common cuts",len(cuts),"grid subdivisions",2**prec,flush=True)
            if (q,m)==(4,3):
                print("smallest dual fully capped",corners[-1],
                      "positive cut magnitudes",[str(Fraction(u,1<<v)) for u,v in cuts])
print("profiles per orientation",total,"dual unresolved",uncertified)
print("minimum b^2/(ac)",Fraction(closest[0],closest[1]),closest[2:])
```
