```python
from math import comb, factorial, pi, tan, log, expm1, floor
from itertools import groupby
from time import monotonic

def endpoints(q):
    m = q*q + 1
    n = 2*m
    D = n-5
    sizes = (m, q+1, 4)
    h0 = (1, q*m, 0)
    h1 = (1, q*m, (m-1)*m*m//4)

    # Pack a polynomial at 2**W. A flag h-number counts labeled maximal
    # chains; hence F*(1) <= 2**n*n!. The extra room covers flat counts.
    w = (factorial(n).bit_length() + 3*n + 23)//8
    half = 1 << (8*w-1)
    cell = half.to_bytes(w, "little")
    def pack(a):
        return int.from_bytes(b"".join(v.to_bytes(w, "little") for v in a), "little")
    def fold(B, d, packed=False):
        # If B=sum c_i p_i and p_i is palindromic of degree i, return
        # sum c_i p_i [d-i+1]_x = (B-x**(d+1)*B(1/x))/(1-x).
        bias = int.from_bytes(cell*(d+1), "little")
        raw = (bias+B).to_bytes(w*(d+1), "little")
        a = [int.from_bytes(raw[i:i+w], "little")-half
             for i in range(0, len(raw), w)]
        p = a[:]
        for j in range(1, d+1):
            p[j] = p[j-1]+a[j]-a[d+1-j]
        if not packed:
            return p
        return pack([v+half for v in p])-bias

    # Lower interval for a nonspanning cyclic t-subset of a block s:
    # Boolean(a) x U_(b-1,b), a=s-t, b=n-s. Compute its F*=Q^{-1}.
    # Write f_k=F*(Boolean(k)), A_k=H*(Boolean(k)). In the full Boolean
    # sum, Q_{g-1}=(-x)^g-Q_g (Q_{-1}=0), giving A_{a+b}.
    # Remove the two forbidden layers of the circuit factor, then insert
    # its actual top layer. V stores the resulting binomial corrections.
    V = {s: [] for s in sizes}
    rows = {s: [1] for s in sizes}
    Fprev = [0]
    F = [1]
    A = [1]
    old = 0
    sums = [0, 0]
    for k in range(n-3):
        cur = pack(F)
        t = n-k
        if t >= 5:
            # Spanning cyclic T has no coloop. A spanning t-set with a
            # coloop has exactly t-1 elements in one unique block.
            lost = [comb(s,t)+(n-s)*comb(s,t-1) for s in sizes]
            for e,h in enumerate((h0,h1)):
                count = comb(n,t)-sum(c*y for c,y in zip(h,lost))
                assert count >= 0
                sums[e] += (-1)**(t-3)*count*cur
        for ix,s in enumerate(sizes):
            b = n-s
            a = k-b
            if a < 0:
                continue
            assert a == len(V[s]) and t == s-a and t >= 4
            row = rows[s]
            moment = sum(c*v for c,v in zip(row,V[s]))
            base = b*old-pack(A)
            actual = base + (fold((-1)**a*moment,k-1,True) if a else 0)
            assert actual > 0
            V[s].append((-1)**a*(b*old-actual-cur))
            rows[s] = [1]+[u+v for u,v in zip(row,row[1:])]+[1]
            for e,h in enumerate((h0,h1)):
                sums[e] += (-1)**(t-2)*h[ix]*comb(s,t)*actual
        # Boolean Eulerian and binomial-Eulerian recurrences.
        a0, f0, prev = A+[0], F+[0], Fprev+[0,0]
        A = [(j+1)*a0[j]+((k+1-j)*a0[j-1] if j else 0)
             for j in range(k+2)]
        Fprev, F = F, [(j+1)*f0[j]+((k+2-j)*f0[j-1]-k*prev[j-1] if j else 0)
                        for j in range(k+2)]
        old = cur

    def gamma(B):
        p = fold(B,D)
        assert p == p[::-1]
        g = []
        for i in range(D//2+1):
            a = p[i]
            g.append(a)
            for k in range(D-2*i+1):
                p[i+k] -= a*comb(D-2*i,k)
        assert not any(p) and min(g) > 0
        return g
    P,R = map(gamma,sums)
    for p,h in zip((P,R),(h0,h1)):
        assert p[0] == comb(n-1,4)-sum(y*comb(s,4) for s,y in zip(sizes,h))
    return P,R

def sgn(p,a,b):
    # sign at -a/2**b; all sign decisions are integer computations.
    v = p[-1]
    shift = 0
    for c in reversed(p[:-1]):
        shift += b
        v = (c << shift)-a*v
    return (v>0)-(v<0)

def normalize(a,b):
    if not a:
        return (0,0)
    t = min(b,(a & -a).bit_length()-1)
    return a>>t,b-t

def separate(P,R,n):
    d = len(P)-1
    for scale in (2,4,8,16,32):
        cuts = [(0,0)]
        last = 1
        for i in range(1,(n-4)*scale//2):
            # Floating point only proposes a dyadic point. Sample more
            # densely where Eulerian roots have higher logarithmic density.
            L = pi/tan(pi*i/((n-4)*scale))
            lv = (-L-2*log(-expm1(-L)))/log(2)
            e = floor(lv)
            a = round(2**(lv-e+18))
            v = normalize(a << max(e-18,0), max(18-e,0))
            if sgn(P,*v) == -last and sgn(R,*v) == -last:
                cuts.append(v)
                last = -last
        far = (1 << (2*n.bit_length()+8),0)
        if sgn(P,*far) == -last and sgn(R,*far) == -last:
            cuts.append(far)
        if len(cuts) == d+1:
            return scale,cuts
    return None,cuts

def directions(P,R,cuts):
    # Compare corresponding endpoint root magnitudes without subtracting
    # approximate roots. A split sign certifies their strict order.
    out = []
    for i,(l,r) in enumerate(zip(cuts,cuts[1:])):
        st = (-1)**i
        for _ in range(64):
            b = max(l[1],r[1])
            v = normalize((l[0] << (b-l[1])) + (r[0] << (b-r[1])), b+1)
            p, q = st*sgn(P,*v), st*sgn(R,*v)
            if p != q:
                out.append("larger" if p < q else "smaller")
                break
            if p == 0:
                out.append("equal")
                break
            if p > 0:
                l = v
            else:
                r = v
        else:
            out.append("?")
    return [(v,len(list(g))) for v,g in groupby(out)]

start = monotonic()
lasttime = 0
lastn = 52
for q in (5,7,9,11,13,17,19):
    n = 2*(q*q+1)
    if monotonic()-start + lasttime*(n/lastn)**5 > 260:
        break
    t0 = monotonic()
    P,R = endpoints(q)
    if q == 5:
        assert (P[-1],R[-1]) == (
            6730496933636849305763476512854963272554833007692966522228,
            6328763728296975501243291635136296860904132081160199597428)
    scale,cuts = separate(P,R,n)
    print("q,rank,gamma degree,constants:",q,n-4,len(P)-1,(P[0],R[0]),
          "certified common sign changes:",len(cuts)-1,"proposal scale:",scale,flush=True)
    if scale is None:
        print("Incomplete separator search; no negative conclusion.",flush=True)
        break
    print("Full-minus-empty endpoint |gamma-root| directions, nearest zero first:",
          directions(P,R,cuts),flush=True)
    lasttime = monotonic()-t0
    lastn = n
    print("seconds:",round(lasttime,2),flush=True)
```
