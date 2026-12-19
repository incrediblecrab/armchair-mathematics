```python
from collections import Counter
from fractions import Fraction
from itertools import chain
from math import ceil, comb, factorial, floor, gcd, lcm, prod
from time import monotonic
from sympy import Poly, Symbol, ZZ

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

start = monotonic()
X = Symbol("g")

def vand(J):
    return prod(y-x for i,y in enumerate(J) for x in J[:i])

def monomials(nodes, vals):
    c = []
    for order in range(len(vals)):
        c.append(vals[0])
        vals = [divmod(b-a, nodes[i+order+1]-nodes[i])
                for i,(a,b) in enumerate(zip(vals,vals[1:]))]
        assert all(rem == 0 for _,rem in vals)
        vals = [q for q,_ in vals]
    p = [c[-1]]
    for i in reversed(range(len(c)-1)):
        p = [c[i]-nodes[i]*p[0]] + [a-nodes[i]*b for a,b in zip(p,p[1:])] + [p[-1]]
    return p

def coefficient_tables(r):
    d = comb(r,2)
    M, G = 3*d, 4*d+1
    Js = {(s,g): tuple(k+g*(s+k//2) for k in range(r))
          for s in (0,1) for g in range(G+1)}
    D = max(d+sum(J) for J in Js.values())
    N = max(J[-1]+r-1 for J in Js.values())
    plan = []
    for mask in range(1,1<<r):
        cols = [j for j in range(r) if mask>>j & 1]
        i = len(cols)-1
        plan.append((i, [(mask^(1<<j), j, (i-k)%2==0) for k,j in enumerate(cols)]))
    samples = {key: [[] for _ in range(M+1)] for key in Js}
    nodes = []
    for z in range(M//2+1):
        nodes.append(-z*(z+1))
        W = 2 + max((factorial(r)*comb(D,m)*((z+1)*N)**m).bit_length() for m in range(M+1))
        B = 1<<W
        mask = (Z(1)<<(W*(M+1)))-1
        offset = (B//2)*sum(1<<(W*m) for m in range(M+1))
        P = [Z(1)]*(N+1)
        for n in range(2,N+1):
            # For p=n-(2z+1), shifting h by z reproduces all factors of P_p.
            p = n-(2*z+1)
            y = P[p] if p>=1 else Z(1)
            hs = chain(range(1,z+1),range(p+z,n)) if p>=1 else range(1,n)
            for h in hs:
                y = (y + ((y*((2*z+1)*h-z*n))<<W)) & mask
            P[n] = y
        for key,J in Js.items():
            dp = [Z(1)]
            for i,terms in plan:
                total = 0
                for prev,j,plus in terms:
                    v = dp[prev]*P[i+J[j]]
                    total = total+v if plus else total-v
                dp.append(total & mask)
            val = int(dp[-1])+offset
            assert val % (B**d) == offset % (B**d)
            val >>= W*d
            for m in range(d,M+1):
                samples[key][m].append((val & (B-1))-B//2)
                val >>= W
    for s in (0,1):
        V = [vand(Js[s,g]) for g in range(G+1)]
        scale = lcm(*V)
        for m in range(d,M+1):
            k = m//2
            tabs = [[] for _ in range(k+1)]
            for g in range(G+1):
                v = samples[s,g][m]
                e = monomials(nodes[:k+1],v[:k+1])
                assert all(sum(a*t**j for j,a in enumerate(e)) == y
                           for t,y in zip(nodes[k+1:],v[k+1:]))
                for u in range(k+1):
                    raw = sum(e[j]*comb(m-2*j,u-j) for j in range(u+1))
                    tabs[u].append(raw*(scale//V[g]))
            for u,tab in enumerate(tabs):
                c = []
                for j in range(2*(m-d)+1):
                    c.append(tab[0])
                    tab = [b-a for a,b in zip(tab,tab[1:])]
                assert tab and not any(tab)
                content = gcd(*c)
                assert content > 0
                yield s,m,u,[v//content for v in c]

def descending(c):
    n = len(c)-1
    p, scale = [c[-1]], 1
    for j in reversed(range(n)):
        scale *= j+1
        p = [p[0]]+[b-j*a for a,b in zip(p,p[1:])]+[scale*c[j]-j*p[-1]]
    h = gcd(*p)
    return [v//h for v in p]

def modular_squarefree(p, prime):
    n = len(p)-1
    if n<=1:
        return True
    a = [v%prime for v in p]
    if not a[0]:
        return False
    b = [v*(n-i)%prime for i,v in enumerate(a[:-1])]
    while len(b)>1:
        inv = pow(b[0],-1,prime)
        steps = len(a)-len(b)+1
        for i in range(steps):
            t = a[i]*inv%prime
            if t:
                for j in range(1,len(b)):
                    a[i+j] = (a[i+j]-t*b[j])%prime
        rem = a[steps:]
        k = next((i for i,v in enumerate(rem) if v), len(rem))
        a,b = b,rem[k:]
    return len(b)==1

def radical(p):
    if modular_squarefree(p,65537):
        return p
    f, roots = p[:], []
    for a in range(-18,10):
        while len(f)>1:
            q = [f[0]]
            for v in f[1:-1]:
                q.append(v+a*q[-1])
            if f[-1]+a*q[-1]:
                break
            if not roots or roots[-1]!=a:
                roots.append(a)
            f = q
    if not any(modular_squarefree(f,q) for q in (65537,1000003)):
        f = [int(v) for v in Poly.from_list(f,X,domain=ZZ).sqf_part().all_coeffs()]
    for a in roots:
        f = [f[0]]+[v-a*w for w,v in zip(f,f[1:])]+[-a*f[-1]]
    return f

def positive_roots(p,tight):
    # Descartes' rule on x=t/(1-t), using integer Bernstein subdivision.
    n = len(p)-1
    bc = [comb(n,j) for j in range(n+1)]
    scale = lcm(*bc)
    stack = [([v*(scale//b) for v,b in zip(reversed(p),bc)],0,1)]
    roots = []
    while stack:
        row,k,D = stack.pop()
        signs = [v>0 for v in row if v]
        var = sum(a!=b for a,b in zip(signs,signs[1:]))
        if not var:
            continue
        if (var==1 and k and k+1<D and row[0] and row[-1]
                and (not tight or 4*D<=(D-k)*(D-k-1))):
            roots.append((Fraction(k,D-k),Fraction(k+1,D-k-1)))
            continue
        shift = min((v & -v).bit_length()-1 for v in row if v)
        if shift:
            row = [v>>shift for v in row]
        left,right = [row[0]<<n],[row[-1]<<n]
        for j in reversed(range(n)):
            row = [a+b for a,b in zip(row,row[1:])]
            left.append(row[0]<<j)
            right.append(row[-1]<<j)
        if not row[0]:
            t = Fraction(2*k+1,2*D-2*k-1)
            roots.append((t,t))
        stack.extend(((left,2*k,2*D),(right[::-1],2*k+1,2*D)))
    return roots

def sign_at(p,t):
    a,b = t.as_integer_ratio()
    y,den = p[0],1
    for v in p[1:]:
        den *= b
        y = y*a+v*den
    return (y>0)-(y<0)

for r in (5,6):
    d = comb(r,2)
    counts = [Counter(),Counter()]
    for s,m,u,c in coefficient_tables(r):
        h = 0
        while True:
            J = [k+h*(s+k//2) for k in range(r)]
            if d+sum(J)-r+int(J[0]==0)>=m:
                break
            h += 1
        assert c[:h]==[0]*h and c[h:] and min(c[h:])>0, (r,s,m,u,h)
        p = descending(c)
        assert p[0]>0
        f = radical(p)
        n = len(f)-1
        refl = [(-v if (n-i)%2 else v) for i,v in enumerate(f)]
        roots = [(-b,-a) for a,b in positive_roots(refl,False)]
        if not f[-1]:
            roots.append((Fraction(0),Fraction(0)))
        roots.extend(positive_roots(f,True))
        roots.sort()
        C = counts[s]
        C["polynomials"] += 1
        C["distinct real roots, summed"] += len(roots)
        C["maximum first positive integer gap"] = max(C["maximum first positive integer gap"],h)
        prev = None
        for lo,hi in roots:
            if prev is None:
                sign = (-1)**(len(p)-1)
            else:
                assert prev[1]<=lo
                sign = sign_at(p,(prev[1]+lo)/2)
                assert sign
            if sign<0:
                C["negative open intervals"] += 1
                if hi>0:
                    C["negative intervals reaching the positive axis"] += 1
                    first = 0 if prev is None else max(0,floor(prev[0])+1)
                    for g in range(first,ceil(hi)):
                        C["nonnegative integers tested in outer enclosures"] += 1
                        assert sign_at(p,Fraction(g))>=0, ("candidate",r,s,g,m,u)
            prev = (lo,hi)
        if m==3*d and u==m//2:
            print("COMPLETE",r,s,dict(C),"seconds",round(monotonic()-start,1),flush=True)
            print("top split first positive gap",h,"nonnegative real root enclosures",
                  [(str(a),str(b)) for a,b in roots if a>=0],flush=True)
        if C["polynomials"]%100==0:
            print("progress",r,s,m,u,round(monotonic()-start,1),flush=True)
        if monotonic()-start>275:
            print("last completed split",r,s,m,u,dict(C),flush=True)
            raise SystemExit
```
