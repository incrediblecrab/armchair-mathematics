```python
from itertools import product, combinations
from math import comb, factorial, prod
import sympy as sp

x = sp.Symbol("x")

def sturm(c):
    p = sp.Poly.from_list(c[::-1], x, domain=sp.ZZ)
    s = p.sqf_part()
    a, b = s, s.diff()
    seq = [a]
    while b:
        seq.append(b)
        rem = a.prem(b if b.LC() > 0 else -b)
        a, b = b, -rem.primitive()[1]
    def variations(vals):
        signs = [v > 0 for v in vals if v != 0]
        return sum(i != j for i, j in zip(signs, signs[1:]))
    return (s.degree(), variations([(-1)**q.degree()*q.LC() for q in seq]),
            variations([q.TC() for q in seq]), variations([q.LC() for q in seq]))

def triangle(s):
    cols = [(1,0,0),(0,1,0),(0,0,1),(1,-1,0),(0,1,-1),(1,0,-s)]
    def det(a,b,c):
        return (a[0]*(b[1]*c[2]-b[2]*c[1]) -
                a[1]*(b[0]*c[2]-b[2]*c[0]) +
                a[2]*(b[0]*c[1]-b[1]*c[0]))
    bases = [sum(1<<j for j in t) for t in combinations(range(6),3)
             if det(*(cols[j] for j in t))]
    return [max((b & a).bit_count() for b in bases) for a in range(64)]

def experiment(w, rank, targets):
    # u counts remaining elements. Its corank as a flat complement is k.
    # T_u=(-1)^k H*_[f,top], T_0=1; nonflat complements have T_u=0.
    # With L=sum_{v<u} binom(u,v)T_v, Props. 4.6-4.7 give
    # (x-1)T_u=L(x)-x^k L(1/x) for every nonempty flat complement.
    dim, n = len(w), sum(w)
    ranges = [range(i+1) for i in w]
    size = prod(map(len,ranges))
    stride = [prod(map(len,ranges[j+1:])) for j in range(dim)]
    delta = [[[((u-v)*stride[j],comb(u,v)) for v in range(u)]
              for u in ranges[j]] for j in range(dim)]
    Z = [[0]*size for _ in w]
    # Theorem 4.9 bounds H*(1) by 2^n n! (at most n! maximal chains).
    # A binomial transform contributes another factor of at most 2^n.
    nb = (factorial(n).bit_length()+2*n+12)//8+1
    B = 1 << (8*nb)
    half = B//2
    bias = [half]
    for j in range(n):
        bias.append(B*bias[-1]+half)
    ans = {}
    coloops = [sum(1<<j for j in range(dim) if (a>>j)&1 and
                   rank[a^(1<<j)] < rank[a]) for a in range(1<<dim)]
    for p,u in enumerate(product(*ranges)):
        a = sum(1<<j for j,v in enumerate(u) if v)
        single = sum(1<<j for j,v in enumerate(u) if v==1)
        inc = []
        for j,t in enumerate(u):
            z = Z[j]
            inc.append(sum(z[p-off]*m for off,m in delta[j][t]))
        if p == 0:
            val = 1
        elif coloops[a] & single:
            val = 0
        else:
            k = sum(u)-rank[a]
            raw = (sum(inc)+bias[k]).to_bytes((k+1)*nb,'little')
            L = [int.from_bytes(raw[i:i+nb],'little')-half for i in range(0,len(raw),nb)]
            co = [0]*k
            h = 0
            for i in range((k+1)//2):
                h += L[k-i]-L[i]
                co[i] = co[k-1-i] = h
            sg = (-1)**k
            assert all(sg*v>=0 for v in co)
            val = sg*int.from_bytes(b''.join((sg*v).to_bytes(nb,'little') for v in co),'little')
            if u in targets:
                c = [sg*v for v in co]
                mu = sum((-1)**(rank[a]-rank[b])*prod(u[j] for j in range(dim) if b>>j&1)
                         for b in range(1<<dim) if b & ~a == 0 and b.bit_count()==rank[b])
                assert c[0] == mu
                ans[u] = c
        for z,add in zip(Z,inc):
            z[p] = val
            val += add
    return ans

targets = {(m,5,5,h,h,h) for h in (2,3) for m in range(1,17)}
targets.add((1,)*6)
runs = []
for s in (1,2):
    ans = experiment((16,5,5,3,3,3), triangle(s), targets)
    assert ans.keys() == targets
    cert = {u:sturm(c) for u,c in ans.items()}
    for u,(d,vm,v0,vp) in cert.items():
        if vm-v0 != d or v0 != vp:
            print("CANDIDATE",s,u,ans[u],cert[u],flush=True)
    print("switch",s,"tested",len(cert),"all simple strictly negative:",
          all(vm-v0==d==len(ans[u])-1 and v0==vp for u,(d,vm,v0,vp) in cert.items()),
          flush=True)
    for u in [(1,)*6,(1,5,5,2,2,2),(16,5,5,3,3,3)]:
        c = ans[u]
        print("sample",s,u,"degree",len(c)-1,"Sturm(degS,V-,V0,V+)",cert[u],
              "coefficients" if u[0]==1 else "first three",c if u[0]==1 else c[:3],flush=True)
    runs.append(ans)
for h in (2,3):
    diffs = [[b-a for a,b in zip(runs[0][u],runs[1][u])]
             for m in range(1,17) for u in [(m,5,5,h,h,h)]]
    print("h",h,"constant-term differences",sorted(set(d[0] for d in diffs)),
          "strict coefficientwise increase in every pair",all(min(d)>0 for d in diffs))
```
