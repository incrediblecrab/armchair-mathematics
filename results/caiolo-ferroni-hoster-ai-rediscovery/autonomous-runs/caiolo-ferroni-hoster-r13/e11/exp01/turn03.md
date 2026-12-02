```python
from collections import Counter
from functools import cache
from math import comb

def geometry(q, N):
    L = [(q**j-1)//(q-1) for j in range(N+1)]
    eta = (-1)**((q-1)//2)
    points, covers, down = {}, {}, {}
    for n in range(N+1):
        for b in range(n+1):
            k = n-b
            for e in ((1,-1) if k else (1,)):
                T = n,b,e
                if k == 0:
                    i = p = m = 0
                elif k % 2:
                    a = e*eta**(k//2)*q**(k//2)
                    i,p,m = L[k-1], (q**(k-1)+a)//2, (q**(k-1)-a)//2
                else:
                    a = e*eta**(k//2)*q**(k//2-1)
                    i,p,m = L[k-1]+a, (q**(k-1)-a)//2, (q**(k-1)-a)//2
                points[T] = L[b]+q**b*i, q**b*p, q**b*m
                C = {U:c for U,c in [((n-1,b-1,e),L[b]*q**k),
                                      ((n-1,b+1,e*eta),i),
                                      ((n-1,b,e),p),((n-1,b,-e),m)] if c}
                assert sum(C.values()) == sum(points[T]) == L[n]
                covers[T] = C
                row = Counter()
                for U,c in C.items():
                    for V,v in down[U].items():
                        row[V] += c*v
                for V,v in row.items():
                    row[V], rem = divmod(v,L[n-V[0]])
                    assert rem == 0
                row[T] = 1
                down[T] = dict(row)
    return points,covers,down

def sturm(h):
    import sympy as sp
    p = sp.Poly.from_list(h[::-1],sp.Symbol("x"),domain=sp.ZZ)
    f = p.sqf_part()
    seq = [f,f.diff()]
    while not seq[-1].is_zero:
        a,b = seq[-2:]
        rem = a.prem(b)
        if rem.is_zero:
            break
        if b.LC() < 0 and (a.degree()-b.degree()+1)%2:
            rem = -rem
        seq.append((-rem).primitive()[1])
    def variations(t):
        values = [(v.LC()*t**v.degree() if t else v.eval(0)) for v in seq if not v.is_zero]
        signs = [1 if v>0 else -1 for v in values if v]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return p.degree(),f.degree(),tuple(variations(t) for t in (-1,0,1))

grid = [((16+j)<<max(0,k),16<<max(0,-k)) for k in range(-16,17) for j in range(16)]

def sign_at(g,cut):
    a,b = cut
    v,den = g[-1],1
    for c in reversed(g[:-1]):
        den *= b
        v = c*den-a*v
    return (v>0)-(v<0)

def certify(g,cuts,r):
    assert g[0]>0 and g[-1]>0
    d = len(g)-1
    if r in cuts and len(cuts[r])==d-1:
        if all(sign_at(g,t)==(-1)**i for i,t in enumerate(cuts[r],1)):
            return "separated"
    bands = [[]]
    for t in grid:
        s = sign_at(g,t)
        if s:
            if s != (-1)**(len(bands)-1):
                bands.append([])
            bands[-1].append(t)
    if len(bands)>=d and d>=1:
        cuts[r] = [band[len(band)//2] for band in bands[1:d]]
        assert all(sign_at(g,t)==(-1)**i for i,t in enumerate(cuts[r],1))
        return "separated"
    deg,sq,(vm,v0,vp) = sturm(g)
    return ("Sturm-simple" if sq==deg else "Sturm-repeated") if vm-v0==sq else "FAIL"

def kernel(T,r,down,span):
    lower = sorted(U for U in down[T] if U[0]<r and span[U]==U[0])
    ranks = {U:U[0] for U in lower}
    ranks[T] = r
    rows,mob,H = {},{},{}
    for t in lower+[T]:
        row = rows[t] = {s:c for s,c in down[t].items() if s in ranks}
        m = Counter({t:1})
        for w,a in row.items():
            if w!=t:
                for s,c in mob[w].items():
                    m[s] -= a*c
        mob[t] = {s:c for s,c in m.items() if c}
        if ranks[t]==0:
            H[t] = [1]
            continue
        K = {s:[0]*(ranks[t]-ranks[s]+1) for s in row if s!=t}
        for w,a in row.items():
            for s,c in mob[w].items():
                if s!=t:
                    K[s][ranks[w]-ranks[s]] += a*c
        h = [0]*ranks[t]
        for s,p in K.items():
            assert sum(p)==0
            v,sign = 0,(-1)**(ranks[t]-ranks[s])
            for i,c in enumerate(p[:-1]):
                v -= sign*c
                for j,u in enumerate(H[s]):
                    h[i+j] += v*u
        H[t] = h
    @cache
    def flag(t,B):
        if not B:
            return 1
        j = B.bit_length()
        return sum(a*flag(s,B^(1<<(j-1))) for s,a in rows[t].items() if ranks[s]==j)
    return H[T], ([flag(T,B) for B in range(16)] if r==5 else None)

def sweep(q,N=24):
    points,covers,down = geometry(q,N)
    for mask in (2,1,3,4,5,6,7):
        counts = {T:sum(v for j,v in enumerate(p) if mask>>j&1) for T,p in points.items()}
        span,aug,cuts = {},{},{}
        stats,ranks = Counter(),Counter()
        for T,row in down.items():
            n,b,e = T
            eq = [U for U in covers[T] if counts[U]==counts[T]]
            span[T] = span[eq[0]] if eq else n
            assert all(span[U]==span[T] for U in eq)
            if not n:
                aug[T] = [1]
                continue
            cap = min(24,span[T])
            S = [[0]*(j//2+1) for j in range(cap)]
            for U,a in row.items():
                j = U[0]
                if j<cap and U in aug:
                    for i,c in enumerate(aug[U]):
                        S[j][i] += a*c
            # Propositions 4.6-4.7 in the gamma basis:
            # G_r = S_{r-1} - G_{r-1} - z G_{r-2}.
            prev,cur = [],[]
            for r,tot in enumerate(S,1):
                nxt = tot[:]
                for i,c in enumerate(cur):
                    nxt[i] -= c
                for i,c in enumerate(prev):
                    nxt[i+1] -= c
                prev,cur = cur,nxt
                if r<5:
                    continue
                g = cur[:]
                while len(g)>1 and not g[-1]:
                    g.pop()
                verdict = certify(g,cuts,r)
                stats[verdict] += 1
                ranks[r] += 1
                checkpoint = q==3 and mask==2 and n==r==5 and b==0
                if checkpoint or verdict=="FAIL":
                    h,flags = kernel(T,r,down,span)
                    R = r-1
                    assert h==[sum(c*comb(R-2*i,j-i) for i,c in enumerate(g)
                                   if i<=j<=R-i) for j in range(R+1)]
                    data = sturm(h)
                    if checkpoint:
                        assert g == ([7965,28470,6000] if e==1 else [4524,19782,4560])
                    nu = next(v for v in range(2,q) if pow(v,(q-1)//2,q)==q-1)
                    diag = [1]*(n-b)
                    if e==-1:
                        diag[-1] = nu
                    print("KERNEL",q,diag+[0]*b,"mask",mask,"r",r,"points",counts[T],
                          "flags",flags,"G",g,"H",h,"Sturm",data,flush=True)
                    if verdict=="FAIL":
                        assert data[2][0]-data[2][1]<data[1]
                        return False
            if cap==n:
                a = cur[:]+[0]*(n//2+1-len(cur))
                for i,c in enumerate(prev):
                    a[i+1] += c
                aug[T] = a
        print("PASS",q,"mask",mask,"cases",sum(stats.values()),"rank24",ranks[24],
              "methods",dict(stats),flush=True)
    return True

for q in (3,5,7):
    if not sweep(q):
        break
```
