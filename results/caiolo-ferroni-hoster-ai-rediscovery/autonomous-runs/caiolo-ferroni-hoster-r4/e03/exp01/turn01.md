```python
from math import comb, gcd
from functools import cache
from collections import Counter
from itertools import product
from time import monotonic

@cache
def gaussian(n, k, q):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

@cache
def K(d):
    # Gamma vector of 1+x+...+x^d, with symmetry degree d.
    return tuple((-1)**j * comb(d-j, j) for j in range(d//2+1))

@cache
def mulK(v, d):
    out = [0] * (len(v) + len(K(d)) - 1)
    for i, z in enumerate(v):
        for j, w in enumerate(K(d)):
            out[i+j] += z*w
    return tuple(out)

def add(out, v, scale):
    for j, z in enumerate(v):
        out[j] += scale*z

@cache
def lower(i, s, q):
    # (-1)^rank times the augmented dual gamma vector for PG(i-1,q) x Boolean(s).
    if i+s == 0:
        return (1,)
    out = [0]*(1+(i+s)//2)
    for h in range(i+1):
        for z in range(s+1):
            d = i+s-h-z
            if d:
                add(out, mulK(lower(h,z,q),d), -gaussian(i,h,q)*comb(s,z))
    return tuple(out)

def compile_family(a,b,c,q):
    # Output G = sum_{j,k} binom(n,j)binom(m,k) W[j,k](t).
    # F = H* ((zeta^rev)^sgn)^(-1). From the defining incidence inverse,
    # F^(-1)[u,v] = (-1)^d (1+x+...+x^d).
    # Eliminating F_top from H*=F (zeta^rev)^sgn replaces K(d) by K(d-1).
    full = {}
    R = a+b+c
    for u,v in product(range(b+1),range(c+1)):
        rank = a+u+v
        top = (u,v) == (b,c)
        width = 1+(rank-int(top))//2
        W = {}
        def term(j,k,P,z):
            if (j,k) not in W:
                W[j,k] = [0]*width
            add(W[j,k],P,z*((-1)**(R+1) if top else -1))

        for i in range(a):
            deficit = a-i
            for j in range((b+deficit-1 if u==b else u)+1):
                e = max(j-b,0)
                for k in range((c+deficit-1-e if v==c else v)+1):
                    if e+max(k-c,0) >= deficit:
                        continue
                    d = rank-i-j-k
                    z = gaussian(a,i,q)
                    if u<b:
                        z *= comb(u,j)
                    if v<c:
                        z *= comb(v,k)
                    term(j if u==b else 0, k if v==c else 0,
                         mulK(lower(i,j+k,q),d-int(top)),z)

        for p,h in product(range(u+1),range(v+1)):
            d = u+v-p-h
            if d == 0:
                continue
            z = (comb(u,p) if u<b else 1)*(comb(v,h) if v<c else 1)
            for (j,k),P in full[p,h].items():
                # On a coordinate's first transition to full, choose its
                # former subset. No other transition introduces that variable.
                term(p if p<b==u else j, h if h<c==v else k,
                     mulK(P,d-int(top)),z)
        full[u,v] = {key:tuple(P) for key,P in W.items() if any(P)}
    return full[b,c]

@cache
def bn(n,k):
    return comb(n,k)

def specialize(W,n,m):
    out = [0]*len(next(iter(W.values())))
    for (j,k),P in W.items():
        z = bn(n,j)*bn(m,k)
        if z:
            add(out,P,z)
    return tuple(out)

def prim(A):
    A = list(A)
    while A and A[-1] == 0:
        A.pop()
    if not A:
        return []
    g = gcd(*A)
    return [v//g for v in A]

def negrem(A,B):
    # Multipliers are positive; primitive normalization preserves Sturm signs.
    A = list(A)
    while len(A)>=len(B):
        off = len(A)-len(B)
        b, s = abs(B[-1]), A[-1]*(1 if B[-1]>0 else -1)
        g = gcd(b,s)
        b,s = b//g,s//g
        A = [v*b for v in A]
        for j,v in enumerate(B):
            A[j+off] -= s*v
        A = prim(A)
    return [-v for v in A]

def variations(vals):
    signs = [z>0 for z in vals if z]
    return sum(s!=t for s,t in zip(signs,signs[1:]))

def sturm(P):
    from fractions import Fraction
    A = prim(P)
    D = len(A)-1
    if D == 0:
        return 0,0,0
    L = [A,prim([j*A[j] for j in range(1,len(A))])]
    while len(L[-1])>1:
        rem = negrem(L[-2],L[-1])
        if not rem:
            break
        L.append(rem)
    if len(L[-1])>1:
        B = L[-1]
        Q = [Fraction(0)]*(len(A)-len(B)+1)
        T = list(map(Fraction,A))
        for i in reversed(range(len(Q))):
            Q[i] = T[i+len(B)-1]/B[-1]
            for j,z in enumerate(B):
                T[i+j] -= Q[i]*z
        assert not any(T)
        from math import lcm
        den = lcm(*(v.denominator for v in Q))
        return sturm([int(v*den) for v in Q])
    return D,variations([(-1)**(len(V)-1)*V[-1] for V in L]),variations([V[0] for V in L])

def direct_check(a,b,c,q,n,m,G):
    # Independent compressed incidence matrices, evaluated at r distinct x.
    # M[Y,X] is the sum of mu(X',Y) over the type-X subflats X' of Y.
    R = a+b+c
    def rk(i,j,k):
        return min(i+j+k,a+min(j,b)+min(k,c))
    states = []
    for i,j,k in product(range(a+1),sorted(set(range(min(n,a+b)+1))|{n}),
                         sorted(set(range(min(m,a+c)+1))|{m})):
        h = rk(i,j,k)
        if i<a and rk(i+1,j,k)==h: continue
        if j<n and rk(i,j+1,k)==h: continue
        if k<m and rk(i,j,k+1)==h: continue
        states.append((h,i,j,k))
    states.sort()
    N, M = [], []
    for y,(ry,i,j,k) in enumerate(states):
        row, mu = {}, {y:1}
        for z,(rz,I,J,T) in enumerate(states[:y]):
            if I<=i and J<=j and T<=k:
                w = gaussian(i,I,q)*bn(j,J)*bn(k,T)
                row[z] = w
                for s,f in M[z].items():
                    mu[s] = mu.get(s,0)-w*f
        row[y] = 1
        N.append(row)
        M.append({s:f for s,f in mu.items() if f})
    ranks = [s[0] for s in states]
    for x in [0]+list(range(2,R+1)):
        H = [1]
        for y in range(1,len(states)):
            # Aggregate (x-1) * reduced reversed sign-twisted characteristic.
            krow = [0]*y
            for z,w in N[y].items():
                for s,f in M[z].items():
                    if s<y:
                        krow[s] += w*f*x**(ranks[z]-ranks[s])
            val = sum((-1)**(ranks[y]-ranks[s])*z*H[s] for s,z in enumerate(krow))
            h,rem = divmod(val,x-1)
            assert rem == 0
            H.append(h)
        assert H[-1] == sum(g*x**j*(1+x)**(R-1-2*j) for j,g in enumerate(G))
    return len(states)

def sizes(cap,q,a,wide):
    powers = (1,2,3,a-1) if wide else (1,2,max(3,a-2))
    ans = {cap,cap+1,cap+2,cap+4}
    for j in powers:
        z = q**j
        ans.update(max(cap,z+h) for h in (-1,0,1))
    return sorted(ans)

def run():
    start = monotonic()
    hist = Counter()
    total = 0
    plans = [(5,2,2),(5,2,3),(6,2,3),(5,3,4),(7,2,4),(7,3,4),(8,3,4)]
    for idx,(a,b,c) in enumerate(plans):
        subtotal = 0
        qs = (2,3,4,5,8,17,64,127) if idx==0 else (2,3,8,17)
        for q in qs:
            W = compile_family(a,b,c,q)
            ns,ms = sizes(b,q,a,idx==0),sizes(c,q,a,idx==0)
            for n,m in product(ns,ms):
                if b==c and n>m:
                    continue
                G = specialize(W,n,m)
                d,vm,v0 = sturm(G)
                total += 1
                subtotal += 1
                hist[a+b+c,len(prim(G))-1,d,vm,v0] += 1
                if G[0]<=0 or d!=vm-v0:
                    print("FAIL (a,b,c,q,n,m)",(a,b,c,q,n,m),"G ascending",G,
                          "sqfree degree,V(-inf),V(0)",(d,vm,v0),flush=True)
                    print("direct types checked",direct_check(a,b,c,q,n,m,G),flush=True)
                    return
            if q==2:
                n,m = b+1,c+2
                G = specialize(W,n,m)
                print("sample",(a,b,c,q,n,m),G,sturm(G),flush=True)
                if idx in (0,1):
                    print("definition check, number of flat types",direct_check(a,b,c,q,n,m,G),flush=True)
            if monotonic()-start>235:
                print("time cutoff at completed field",(a,b,c,q),"total",total,"hist",sorted(hist.items()),flush=True)
                return
        print("completed",(a,b,c),"fields",qs,"count",subtotal,flush=True)
        mulK.cache_clear()
        lower.cache_clear()
    print("TOTAL",total,"hist keys (r,degree,sqfree degree,V(-inf),V(0))",sorted(hist.items()),flush=True)

run()
```
