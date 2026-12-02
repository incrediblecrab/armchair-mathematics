```python
from math import comb, factorial
from time import monotonic
from fractions import Fraction

start = monotonic()

def gamma_rows(m, R, first):
    # With W=sum_{j<r} B_rj V_j, symmetry of V_j in degree j gives
    # (1-x)H_r = W(x)-x^r W(1/x), and V_r=H_r-W.
    B, tri, mass, bound = [1], [], [1], 1
    for r in range(1, R+1):
        a = 1+(r-1)*m
        B = [a*v+w for v,w in zip(B+[0], [0]+B)]
        tri.append(B)
        b = [v*w for v,w in zip(B,mass)]
        mass.append(sum((r-j-1)*v for j,v in enumerate(b)))
        bound = max(bound,sum(b),mass[-1])
    # Pack nonnegative integer coefficient vectors. Their evaluations
    # at 1 above bound every digit of every packed dot product.
    size = (bound.bit_length()+7)//8
    V = [1]
    for r,B in enumerate(tri,1):
        packed = sum(a*v for a,v in zip(B,V))
        raw = packed.to_bytes(r*size,'little')
        W = [int.from_bytes(raw[i:i+size],'little') for i in range(0,len(raw),size)]
        H, acc = [], 0
        for i in range(r):
            acc += W[i]-(W[r-i] if i else 0)
            H.append(acc)
        v = [h-w for h,w in zip(H,W)]
        assert H==H[::-1] and sum(v)==mass[r]
        V.append(int.from_bytes(b''.join(c.to_bytes(size,'little') for c in v),'little'))
        if r>=first:
            g = []
            for k in range((r-1)//2+1):
                g.append(H[k]-sum(c*comb(r-1-2*j,k-j) for j,c in enumerate(g)))
            yield r,g

def power_coeffs(values):
    # Newton interpolation at u=0,1,...,r, followed by nested
    # multiplication in the basis 1,u,u(u-1),... .
    C = []
    for h in range(len(values)-1):
        f = factorial(h)
        c = [v//f for v in values[0]]
        assert all(f*a==b for a,b in zip(c,values[0]))
        C.append(c)
        values = [[b-a for a,b in zip(v,w)] for v,w in zip(values,values[1:])]
    assert not any(values[0])
    P = [C[-1]]
    for h in reversed(range(len(C)-1)):
        P = [[a-h*b for a,b in zip(C[h],P[0])]] + [
            [a-h*b for a,b in zip(v,w)] for v,w in zip(P,P[1:])
        ] + [P[-1]]
    return P

def sign_at(p,a,q):
    # Sign at -a/2^q by homogeneous integer Horner evaluation.
    v,shift = p[-1],0
    for c in reversed(p[:-1]):
        shift += q
        v = (c<<shift)-a*v
    return (v>0)-(v<0)

def cuts(rows,bits):
    p = rows[0]
    assert all(c>0 for c in p) and all(f[0]>0 for f in rows)
    d = len(p)-1
    # Enestrom-Kakeya bounds on row zero; put a margin on both ends.
    exps = [a.bit_length()-b.bit_length() for a,b in zip(p,p[1:])]
    probes, want, b = [(0,0)], -1, 1<<bits
    for e in range(min(exps)-2,max(exps)+4):
        for h in range(b):
            a,q = b+h,bits-e
            if q<0:
                a,q = a<<(-q),0
            else:
                k = min(q,(a&-a).bit_length()-1)
                a,q = a>>k,q-k
            if sign_at(p,a,q)==want and all(sign_at(f,a,q)==want for f in reversed(rows[1:])):
                probes.append((a,q))
                want = -want
                if len(probes)==d+1:
                    return probes
    return probes

def certify(rows):
    for bits in (4,6,8):
        s = cuts(rows,bits)
        if len(s)==len(rows[0]):
            return s
    return s

graphs = dict(gamma_rows(1,200,73))
graph_miss = []
for r,g in graphs.items():
    s = certify([g])
    if len(s)!=len(g):
        graph_miss.append((r,len(s)-1))
print("K_(r+1), ranks 73..200, unresolved:",graph_miss,"seconds",int(monotonic()-start),flush=True)

R = 128
samples = {r:[] for r in range(73,R+1)}
for h in range(R+1):
    for r,g in gamma_rows(3+h,R,max(73,h)):
        samples[r].append(g)
    if h%32==0:
        print("sample u =",h,"seconds",int(monotonic()-start),flush=True)

miss = []
for r,values in samples.items():
    P = power_coeffs(values)
    assert P[0]==values[0]
    assert [sum((-2)**i*row[k] for i,row in enumerate(P))
            for k in range(len(P[0]))]==graphs[r]
    s = certify(P)
    if len(s)!=len(P[0]):
        miss.append((r,len(s)-1))
    if r%8==0:
        print("ray m>=3 through rank",r,"unresolved",miss,"seconds",int(monotonic()-start),flush=True)
    if r==R:
        print("rank",r,"gamma degree",len(P[0])-1,"sign changes",len(s)-1,
              "first/last positive cut magnitudes",
              [str(Fraction(a,1<<q)) for a,q in (s[1],s[-1])])
```
