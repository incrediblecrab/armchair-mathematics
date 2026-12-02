```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, sqrt
import numpy as np
import sympy as sp

x = sp.Symbol("x")

def geometry(q, N):
    eta = (-1)**((q-1)//2)
    L = [(q**j-1)//(q-1) for j in range(N+1)]
    points, covers, down = {}, {}, {}
    for n in range(N+1):
        for b in range(n+1):
            k = n-b
            for e in ((1,-1) if k else (1,)):
                T = (n,b,e)
                if not k:
                    i = p = m = 0
                elif k % 2:
                    a = e*eta**(k//2)*q**(k//2)
                    i = L[k-1]
                    p,m = (q**(k-1)+a)//2,(q**(k-1)-a)//2
                else:
                    a = e*eta**(k//2)*q**(k//2-1)
                    i = L[k-1]+a
                    p = m = (q**(k-1)-a)//2
                points[T] = (L[b]+q**b*i, q**b*p, q**b*m)
                C = {U:c for U,c in [((n-1,b-1,e),L[b]*q**k),
                                      ((n-1,b+1,e*eta),i),
                                      ((n-1,b,e),p),((n-1,b,-e),m)] if c}
                assert sum(C.values()) == sum(points[T]) == L[n]
                covers[T] = C
                row = defaultdict(int)
                for U,c in C.items():
                    for V,v in down[U].items():
                        row[V] += c*v
                for V,v in row.items():
                    row[V],rem = divmod(v,L[n-V[0]])
                    assert not rem
                row[T] = 1
                assert row[(0,0,1)] == 1
                down[T] = dict(row)
    return points,covers,down

def lift(g,R):
    return [sum(c*comb(R-2*i,j-i) for i,c in enumerate(g) if i<=j<=R-i)
            for j in range(R+1)]

def sturm(h):
    p = sp.Poly.from_list(h[::-1],x,domain=sp.ZZ)
    f = p.sqf_part()
    seq = [f]
    if f.degree():
        seq.append(f.diff())
    while len(seq)>1:
        a,b = seq[-2:]
        rem = a.prem(b)
        if rem.is_zero:
            break
        if b.LC()<0 and (a.degree()-b.degree()+1)%2:
            rem = -rem
        seq.append((-rem).primitive()[1])
    def var(t):
        v = [p.eval(0) if not t else p.LC()*t**p.degree() for p in seq]
        s = [int(sp.sign(w)) for w in v if w]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return p.degree(), f.degree(), (var(-1),var(0),var(1))

def kernel(T,r,down,span,flagcheck):
    U = sorted(V for V in down[T] if V[0]<r and span[V]==V[0])
    ix = {V:i for i,V in enumerate(U)}
    ranks = [V[0] for V in U]+[r]
    rows = [{ix[V]:a for V,a in down[W].items() if V in ix} for W in U+[T]]
    rows[-1][len(U)] = 1
    mob,H = [],[]
    for t,row in enumerate(rows):
        rt = ranks[t]
        m = Counter({t:1})
        for w,a in row.items():
            if w<t:
                for s,c in mob[w].items():
                    m[s] -= a*c
        mob.append({s:c for s,c in m.items() if c})
        if not rt:
            H.append([1])
            continue
        K = {s:[0]*(rt-ranks[s]+1) for s in row if s<t}
        for w,a in row.items():
            for s,c in mob[w].items():
                if s<t:
                    K[s][ranks[w]-ranks[s]] += a*c
        h = [0]*rt
        for s,p in K.items():
            assert sum(p)==0
            sign,v = (-1)**(rt-ranks[s]),0
            for i,c in enumerate(p[:-1]):
                v -= sign*c
                for j,u in enumerate(H[s]):
                    h[i+j] += v*u
        H.append(h)
    if flagcheck:
        @lru_cache(None)
        def f(t,B):
            if not B:
                return 1
            j = B.bit_length()
            return sum(c*f(s,B^(1<<(j-1))) for s,c in rows[t].items() if ranks[s]==j)
        flags = [f(len(U),B) for B in range(1<<(r-1))]
        beta = flags[:]
        for j in range(r-1):
            for B in range(len(beta)):
                if B>>j&1:
                    beta[B] -= beta[B^(1<<j)]
        g = [0]*((r-1)//2+1)
        for B in range(1<<(r-2)):
            if not (B & (B<<1)):
                g[B.bit_count()] += beta[(len(beta)-1)^B]
        assert lift(g,r-1)==H[-1]
        print("FLAG CHECK",flags,"gamma",g,flush=True)
    return H[-1]

def signcheck(g,cuts):
    if len(cuts)!=len(g)-2:
        return False
    last_a,last_b = 0,1
    for i,(a,b) in enumerate(cuts,1):
        if a*last_b<=last_a*b:
            return False
        last_a,last_b = a,b
        v,den = g[-1],1
        for c in reversed(g[:-1]):
            den *= b
            v = c*den-a*v
        if (-1)**i*v<=0:
            return False
    return True

def test(g,cache,r):
    assert min(g)>=0 and g[0]>0 and g[-1]>0
    key = r,len(g)
    if key in cache and signcheck(g,cache[key]):
        return "cached"
    roots = np.roots([c/max(g) for c in reversed(g)])
    if all(z.real<0 and abs(z.imag)<1e-7*abs(z.real) for z in roots):
        ts = sorted(-float(z.real) for z in roots)
        cuts = [sqrt(a*b).as_integer_ratio() for a,b in zip(ts,ts[1:])]
        if signcheck(g,cuts):
            cache[key] = cuts
            return "new"
    deg,sq,(vm,v0,vp) = sturm(g)
    return ("simple-sturm" if sq==deg else "multiple-sturm") if vm-v0==sq else "failure"

def experiment(q,N):
    points,covers,down = geometry(q,N)
    cache = {}
    for mask in (2,1,3,4,5,6,7):
        cnt = {T:sum(v for j,v in enumerate(p) if mask>>j&1) for T,p in points.items()}
        span,aug = {},{}
        stats,rankcounts = Counter(),Counter()
        for T,row in down.items():
            n,b,e = T
            eq = [U for U in covers[T] if cnt[U]==cnt[T]]
            span[T] = span[eq[0]] if eq else n
            assert all(span[U]==span[T] for U in eq)
            if not n:
                aug[T] = [1]
                continue
            cap = min(span[T],24)
            S = [[0]*(j//2+1) for j in range(cap)]
            for U,a in row.items():
                j = U[0]
                if j<cap and U in aug:
                    for i,c in enumerate(aug[U]):
                        S[j][i] += a*c
            if cap>=2:
                assert S[1]==[cnt[T]]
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
                verdict = test(g,cache,r)
                stats[verdict] += 1
                rankcounts[r] += 1
                check = (q,mask,T,r)==(3,2,(5,0,1),5)
                if check or verdict=="failure":
                    h = kernel(T,r,down,span,check)
                    assert lift(g,r-1)==h
                    print("KERNEL",q,mask,T,r,"points",cnt[T],"gamma",g,
                          "H",h,"Sturm",sturm(h),flush=True)
                    if verdict=="failure":
                        nu = next(a for a in range(2,q) if pow(a,(q-1)//2,q)==q-1)
                        diag = [1]*(n-b)
                        if e<0:
                            diag[-1] = nu
                        print("DIAGONAL",diag+[0]*b,"mask bits 1=zero 2=square 4=nonsquare")
                        return False
            if n==cap:
                a = cur[:]+[0]*(n//2+1-len(cur))
                for i,c in enumerate(prev):
                    a[i+1] += c
                aug[T] = a
        print("PASS q,mask,total,rank24,methods:",q,mask,sum(stats.values()),
              rankcounts[24],dict(stats),flush=True)
    return True

for q in (3,5,7):
    if not experiment(q,24):
        break
```
