```python
from functools import cache
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
y = sp.Symbol("y")
width = 300
X = 1 << width
geom = [(X**j - 1)//(X - 1) for j in range(17)]

# D coordinates are (1_left,e_i,1_right,e_j); 2 denotes omega.
def twice(v):
    a, b = v & 85, (v >> 1) & 85
    return b | ((a ^ b) << 1)

@cache
def span(gens):
    S = {0}
    for v in gens:
        if v not in S:
            w = twice(v)
            S = {s ^ z for s in S for z in (0,v,w,v^w)}
    return frozenset(S)

def vec(u, side):
    return ((u & 1) | ((u & 2) << 1)) << (4*side)

f = (2 ^ 16, 1 ^ 32)
extra = tuple(u ^ ((1^u)<<2) ^ (v<<4) ^ ((1^v)<<6)
              for u,v in [(2,3),(3,2)])

# Binary affine chart flats, modulo GL fixing U=<1_side,e_endpoint>
# pointwise. H: projected flat contains 0; N: it does not.
# The separate integer h is the dimension of its affine projection to V/U.
types = [(0,0,0)]
for K in (1,3,5,9,15):
    elems = [i for i in range(4) if (K>>i)&1]
    types += [(1,K,c) for c in range(4) if c == min(c^i for i in elems)]
    types += [(2,K,0)]

def central(t, side):
    p,K,c = t
    g = [vec(u,side) for u in range(1,4) if K>>u & 1]
    if p == 1:
        g.append(f[side] ^ vec(c,side))
    return g

def closed(t, side, S):
    p,K,c = t
    sl = {u for u in range(4) if f[side]^vec(u,side) in S}
    if p == 0:
        return not sl
    ku = {u for u in range(4) if K>>u & 1}
    if p == 1:
        return sl == {c^u for u in ku}
    # For N the distinguished noncentral generator is f_side+w_star.
    return not sl and {u for u in range(4) if vec(u,side) in S} == ku

def templates(deleted):
    ans = {}
    for i,t in enumerate(types):
        for j,u in enumerate(types):
            for e in range(4 if deleted else 1):
                g = central(t,0)+central(u,1)+[v for z,v in enumerate(extra) if e>>z&1]
                S = span(tuple(sorted(set(g))))
                if deleted and e != sum(1<<z for z,v in enumerate(extra) if v in S):
                    continue
                if closed(t,0,S) and closed(u,1,S):
                    dc = (len(S).bit_length()-1)//2
                    assert 4**dc == len(S)
                    ans[i,j,e] = dc + (t[0]==2) + (u[0]==2)
    return ans

@cache
def gb(n,k):
    if not 0 <= k <= n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(n-1,k-1) + (1<<k)*gb(n-1,k)

def inside(T,h,t,l):
    P,K,C = T
    p,J,c = t
    if not p:
        return int(l == 0)
    if not P or l>h or J & ~K:
        return 0
    delta = (K.bit_count().bit_length()-1) - (J.bit_count().bit_length()-1)
    if p == 1:
        if P != 1 or not (K >> (C^c)) & 1:
            return 0
        return gb(h,l) << (delta*l)
    nproj = (1 << (h-l)) - (P==1)
    return (nproj * gb(h,l)) << (delta*(l+1))

chart = [(i,h) for i,t in enumerate(types)
         for h in (range(1) if not t[0] else range(15-(t[0]==2)))]
below = []
for i,h in chart:
    row = []
    for z,(j,l) in enumerate(chart):
        m = inside(types[i],h,types[j],l)
        if m:
            row.append((z,m))
    below.append(row)
full_type = types.index((1,15,0))
weight = {s:dict(below[chart.index((full_type,s-2))]) for s in range(4,17)}

expected = {
 (4,4,0): [1,30,435,3220,12065,16032,7623,926,1],
 (4,4,1): [1,32,496,4024,17121,31564,22519,3726,1],
 (4,5,0): [1,46,1035,11040,61375,135573,114144,34463,2798,1],
 (4,5,1): [1,48,1128,13012,80351,228161,287120,140319,14414,1],
}
anchor = {
 (4,4,0,7):[102312,3650380,11180214,2417958],
 (4,4,1,8):[161280,9801640,55606969,38674970],
 (4,5,0,9):[2381400,189844044,1645794166,2353119287,303528211],
 (4,5,1,9):[4842936,431179116,3886086680,5628230583,725486053],
}

def sturm(g):
    P = sp.Poly.from_list(g,gens=y,domain=sp.ZZ)
    sf = P.sqf_part()
    dz = int(sf.eval(0)==0)
    if dz:
        sf = sf.exquo(sp.Poly(y,y,domain=sp.ZZ))
    seq = [sf]
    if sf.degree():
        seq.append(sf.diff().primitive()[1])
    while seq[-1].degree() > 0:
        a,b = seq[-2:]
        c = a.prem(b)
        assert not c.is_zero
        negscale = b.LC()<0 and (a.degree()-b.degree()+1)%2==1
        seq.append((c if negscale else -c).primitive()[1])
    def var(values):
        signs = [v>0 for v in values if v]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    v = (var([p.LC()*(-1)**p.degree() for p in seq]),
         var([p.eval(0) for p in seq]),var([p.LC() for p in seq]))
    return P.degree(),sf.degree(),dz,v

def gamma(H):
    n = len(H)-1
    out = []
    for i in range(n//2+1):
        c = H[i]
        out.append(c)
        for j in range(n-2*i+1):
            H[i+j] -= c*comb(n-2*i,j)
    assert not any(H)
    return out

allQ = defaultdict(list)
stats = Counter()
samples = {}
def scan(deleted):
    tm = templates(deleted)
    ne = 4 if deleted else 1
    levels = [[] for _ in range(15)]
    for i,(ti,h) in enumerate(chart):
        for j,(tj,l) in enumerate(chart):
            for e in range(ne):
                base = tm.get((ti,tj,e))
                if base is not None and base+h+l<15:
                    levels[base+h+l].append((i,j,e))
    print("deleted",deleted,"closed central templates",len(tm),
          "orbit counts r=0..14",list(map(len,levels)),flush=True)
    table = [[[None]*len(chart) for _ in chart] for _ in range(ne)]
    for k,states in enumerate(levels):
        for i,j,e in states:
            if k == 0:
                value = 1
            else:
                S = [0]*k
                for d in range(ne):
                    if d & ~e:
                        continue
                    for ii,n in below[i]:
                        row = table[d][ii]
                        for jj,m in below[j]:
                            entry = row[jj]
                            if entry is not None:
                                t,v = entry
                                S[t] += (n*m)*v
                value = sum((1 if (k-t)%2 else -1)*geom[k-t+1]*v
                            for t,v in enumerate(S))
            table[e][i][j] = (k,value)
    print("inverted",deleted,round(monotonic()-start,1),flush=True)

    for a in range(4,17):
        # Apply the two independent orbit multiplicities as separate sums.
        left = [defaultdict(int) for _ in levels]
        nums = [defaultdict(int) for _ in levels]
        for k,states in enumerate(levels):
            for i,j,e in states:
                n = weight[a].get(i,0)
                if n:
                    left[k][j] += n*table[e][i][j][1]
                    nums[k][j] += n
        for b in range(a,17):
            wb = weight[b]
            G = [sum(wb.get(j,0)*v for j,v in row.items()) for row in left]
            prof = [sum(wb.get(j,0)*v for j,v in row.items()) for row in nums]
            assert prof[1] == (1<<a)+(1<<b)-2+2*deleted
            if (a,b,deleted) in expected:
                ref = expected[a,b,deleted]
                assert prof[:len(ref)] == ref and not any(prof[len(ref):])
            for r in range(7,min(15,a+b)+1):
                V = sum((1 if (r-k)%2 else -1)*geom[r-k]*G[k] for k in range(r))
                # Base X exceeds H*(1): at most N^(r-1) maximal flags,
                # each contributing at most 2^(r-1) by Theorem 4.9.
                H = [(V>>(width*i)) & (X-1) for i in range(r)]
                assert V>>(width*r)==0 and H==H[::-1]
                g = gamma(H)
                key = (a,b,deleted,r)
                if key in anchor:
                    assert g == anchor[key]
                deg,sfd,z,sig = sturm(g)
                stats[deleted,r,deg,sfd,z,sig] += 1
                if sig[0]-sig[1] != sfd:
                    print("CANDIDATE",key,"Q descending",g,"certificate",(deg,sfd,z,sig),flush=True)
                allQ[r].append((key,g))
                if (a,b,r) in [(4,16,15),(16,16,15)]:
                    samples[key]=g
    print("scanned",deleted,round(monotonic()-start,1),flush=True)

for deleted in (0,1):
    scan(deleted)
print("Sturm summaries (deleted,r,deg,nonzero sqf degree,zero,variations):")
for k,n in sorted(stats.items()):
    print(k,n)
print("samples Q descending",samples)

# Use floating roots only to propose shared separators. Verify each sign
# on the integer homogenization of Q at the reported rational.
for r,rows in sorted(allQ.items()):
    boxes = []
    for key,g in rows:
        rr = np.roots([c/g[0] for c in g])
        if max(abs(rr.imag)) > 1e-8:
            break
        boxes.append(sorted(rr.real))
    if len(boxes)!=len(rows):
        continue
    cuts = []
    for i in range(len(boxes[0])-1):
        lo,hi = max(v[i] for v in boxes),min(v[i+1] for v in boxes)
        if not lo<hi:
            break
        for den in (1,2,4,8,16,32,64,256,1024,1048576):
            cut = Fraction(round((lo+hi)*den/2),den)
            if lo<float(cut)<hi:
                break
        cuts.append(cut)
    def sign_at(g,v):
        a,b=v.numerator,v.denominator
        s=sum(c*a**(len(g)-1-j)*b**j for j,c in enumerate(g))
        return (s>0)-(s<0)
    d=(r-1)//2
    ok = len(cuts)==d-1 and all(g[0]>0 and g[-1]>0 and
        all(sign_at(g,v)==(-1)**(d-i-1) for i,v in enumerate(cuts)) for key,g in rows)
    print("rank",r,"cases",len(rows),"certified common interior cuts",
          [str(c) for c in cuts] if ok else None,flush=True)
```
