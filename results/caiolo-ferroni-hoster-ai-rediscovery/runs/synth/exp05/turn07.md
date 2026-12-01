```python
from itertools import combinations
from functools import lru_cache
from math import comb, factorial
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
N = 26
nb = (factorial(N).bit_length() + 2*N + 16)//8 + 1
B = 1 << (8*nb)
half = B//2
bias = [half]
for _ in range(N):
    bias.append(B*bias[-1]+half)
choose = [[comb(i,j) for j in range(i+1)] for i in range(N+1)]

# Order a simplex of suffix count vectors by total, then lexicographically.
# Every smaller-budget simplex is a prefix in this order.
@lru_cache(None)
def axis_index(dim):
    out = [[] for _ in range(N+1)]
    pos = 0
    for degree in range(N+1):
        for i in range(degree+1):
            length = comb(degree-i+dim-2,dim-2)
            out[i].extend(range(pos,pos+length))
            pos += length
    return tuple(np.asarray(a,dtype=np.int32) for a in out)

def run(s):
    lines = (11,22,37,56) if s==1 else (11,22,37)
    rank = [min(2,m.bit_count()) if m.bit_count()<=2 or any(m&L==m for L in lines)
            else 3 for m in range(64)]
    coloop = [sum(1<<j for j in range(6) if rank[m&~(1<<j)]<rank[m]) for m in range(64)]
    ans = {}
    u = [0]*6
    def solve(dim,budget,mask,single,ext):
        if dim==1:
            vals = []
            out = []
            for i in range(budget+1):
                u[5] = i
                a = mask | (32 if i else 0)
                bad = coloop[a] & (single | (32 if i==1 else 0))
                k = N-budget+i-rank[a]
                lo = sum(z*c for z,c in zip(vals,choose[i]))
                if bad:
                    t = 0
                elif not a:
                    t = 1
                else:
                    # For complement u of a flat, T=(-1)^k H*_[f,top].
                    # L is the proper binomial sum of T below u.
                    # (x-1)T = L(x) - x^k L(1/x).
                    raw = (bias[k]+lo+ext[i]).to_bytes((k+1)*nb,'little')
                    h = 0
                    sg = (-1)**k
                    first = []
                    for j in range((k+1)//2):
                        h += int.from_bytes(raw[(k-j)*nb:(k-j+1)*nb],'little')
                        h -= int.from_bytes(raw[j*nb:(j+1)*nb],'little')
                        first.append((sg*h).to_bytes(nb,'little'))
                    p = int.from_bytes(b''.join(first+first[:k//2][::-1]),'little')
                    t = sg*p
                    if a==63 and (u[0],u[4]) <= (u[1],u[5]) <= (u[2],u[3]):
                        ans[tuple(u)] = p
                vals.append(t)
                out.append(lo+t)
            return np.array(out,dtype=object)
        size = comb(budget+dim,dim)
        out = np.empty(size,dtype=object) if dim<6 else None
        blocks = []
        j = 6-dim
        for i in range(budget+1):
            u[j] = i
            length = comb(budget-i+dim-1,dim-1)
            ids = axis_index(dim)[i][:length]
            e = ext[ids] if ext is not None else np.zeros(length,dtype=object)
            if i:
                for v in range(i):
                    if len(blocks[v])>2*length:
                        blocks[v] = blocks[v][:length].copy()
                lo = blocks[0][:length].copy()
                for v in range(1,i):
                    lo += choose[i][v]*blocks[v][:length]
                e += lo
            z = solve(dim-1,budget-i,mask|((1<<j) if i else 0),
                      single|((1<<j) if i==1 else 0),e)
            blocks.append(z)
            if out is not None:
                out[ids] = z+lo if i else z
        return out
    solve(6,N,0,0,None)
    print("Triangle switch",s,"canonical weights",len(ans),"elapsed",round(monotonic()-start,1),flush=True)
    return ans

A = run(1)
D = run(2)
assert A.keys()==D.keys()
def coeff(p,d):
    bs = p.to_bytes(nb*(d+1),'little')
    return tuple(int.from_bytes(bs[i:i+nb],'little') for i in range(0,len(bs),nb))
def gamma(c):
    d = len(c)-1
    g = []
    for i in range(d//2+1):
        g.append(c[i]-sum(z*comb(d-2*j,i-j) for j,z in enumerate(g)))
    return tuple(g)

layers = {n:set() for n in range(6,N+1)}
diffs = {}
same = True
labelled = inc = ginc = 0
for u,p in A.items():
    pairs = {(u[0],u[4]),(u[1],u[5]),(u[2],u[3])}
    mult = {1:1,2:3,3:6}[len(pairs)]
    labelled += mult
    n = sum(u)
    d = n-4
    q = D[u]
    a,b = coeff(p,d),coeff(q,d)
    assert a==a[::-1] and b==b[::-1] and b[0]-a[0]==u[3]*u[4]*u[5]
    ga,gb = gamma(a),gamma(b)
    assert min(ga+gb)>0
    layers[n].update((ga,gb))
    inc += mult*all(i<j for i,j in zip(a,b))
    ginc += mult*all(i<j for i,j in zip(ga,gb))
    key = (sum(u[:3]),tuple(sorted(u[3:])))
    same = same and diffs.setdefault(key,q-p)==q-p
assert labelled==comb(N,6)
print("All positive weights total <=",N,": labelled pairs",labelled,
      "strict increases H*, gamma",inc,ginc,
      "switch difference determined by sum of vertex weights and unordered side weights",same,
      "difference parameter classes",len(diffs),flush=True)
del A,D

def sign(g,a,b):
    # Evaluate at -a/b after clearing the positive denominator.
    z = g[-1]
    pw = 1
    for c in reversed(g[:-1]):
        pw *= b
        z = c*pw-a*z
    return (z>0)-(z<0)
def brackets(polys,d):
    k = d//2
    for sub in (1,2,4,8,16,32):
        prev = 1
        points = []
        for j in range(-sub*(d+6),sub*(d+4)):
            if len(points)==k-1: break
            e,f = divmod(j,sub)
            a,b = (sub+f)<<max(0,e), sub<<max(0,-e)
            if all(sign(g,a,b)==-prev for g in polys):
                prev = -prev
                points.append((j,sub))
        if len(points)==k-1:
            return points
    return None

def exact_sturm(c):
    x = sp.Symbol("x")
    a = sp.Poly.from_list(c[::-1],x,domain=sp.ZZ).sqf_part()
    d = a.degree()
    seq = [a]
    b = a.diff()
    while b:
        seq.append(b)
        r = a.prem(b if b.LC()>0 else -b)
        a,b = b,-r.primitive()[1]
    def var(v):
        sig = [i>0 for i in v if i]
        return sum(i!=j for i,j in zip(sig,sig[1:]))
    return (d,var([(-1)**p.degree()*p.LC() for p in seq]),var([p.TC() for p in seq]),
            var([p.LC() for p in seq]))

common = 0
for n,P in layers.items():
    d = n-4
    pts = brackets(P,d)
    if pts is not None:
        common += 1
    else:
        for g in P:
            if brackets([g],d) is None:
                h = [sum(z*comb(d-2*j,i-j) for j,z in enumerate(g) if j<=i<=d-j)
                     for i in range(d+1)]
                cert = exact_sturm(h)
                if cert!=(d,d,0,0):
                    print("CHECK total",n,"gamma",g,"H*",h,"Sturm",cert,flush=True)
    if n in (6,12,18,22,26) or pts is None:
        print("total",n,"degree",d,"distinct H*",len(P),"shared interior gamma cuts (j,sub)",
              pts,flush=True)
print("Common negative brackets for entire layers",common,"of",N-5,
      "distinct H* over all totals",sum(map(len,layers.values())),
      "elapsed",round(monotonic()-start,1),flush=True)
```
