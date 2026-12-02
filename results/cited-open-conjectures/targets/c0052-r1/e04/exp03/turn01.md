```python
from math import comb, factorial, gcd, prod
from itertools import combinations
from functools import reduce

def binom(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def series(g, j, l):
    # [v^l](1-v)^(-g)(1+v)^(-j), for l <= 4.
    a, b = g-j, g+j
    if l < 0: return 0
    if l == 0: return 1
    if l == 1: return a
    if l == 2: return (a*a+b)//2
    if l == 3: return a*(a*a+3*b+2)//6
    return (a**4+6*a*a*b+8*a*a+3*b*b+6*b)//24

def insert(F, degree, r, cap):
    # a=(y+z)/2, b=(y-z)/2. Keys (h,j) denote x^h a^(degree-h-j) b^j.
    # V=uX satisfies V=u(x+u*(a^2/(1-V)^2-b^2/(1+V)^2)).
    # The substituted monomial is u^(-h) V^h a^g b^j/(1-V)^g/(1+V)^j.
    out = {}
    for (h,j), value in F.items():
        g = degree-h-j
        for s in range(r+1):
            L = r-s
            k = h+L
            if s > k: continue
            H = k-s
            for t in range(min(s,(cap-j)//2)+1):
                J = j+2*t
                G = g+2*(s-t)
                if s == 0:
                    coef = series(g,j,r)
                elif L == 0:
                    coef = comb(h,s)
                else:
                    v = (h*series(G,J,L) + g*series(G+1,J,L-1)
                         - j*series(G,J+1,L-1))
                    # The binomial for choosing the t negative terms is
                    # included before division; individual summands are integral.
                    num = comb(k,s)*comb(s,t)*v
                    coef, rem = divmod(num,k)
                    assert rem == 0
                if s == 0 or L == 0:
                    coef *= comb(s,t)
                if t%2: coef = -coef
                if coef:
                    key = (H,J)
                    out[key] = out.get(key,0) + coef*value
    return {key:v for key,v in out.items() if v}

def reduced(F, N, i, cap):
    assert N%2 == 0
    d = N//2-i
    m, e = divmod(d,2)
    R = [F.get((2*i+1,2*k),0) for k in range(min(d,cap//2)+1)]
    # At a=1, v=b^2, the row is
    # 2^e(1+v)^e sum_j 16^j C_j v^j(1-v)^(2m-2j).
    C = []
    for j in range(min(m,len(R)-1)+1):
        lead = R[j]
        c, rem = divmod(lead, 2**e * 16**j)
        assert rem == 0
        C.append(c)
        for k in range(j,len(R)):
            l = k-j
            u = binom(2*m-2*j,l) - e*binom(2*m-2*j,l-1)
            R[k] -= lead*((-1)**l)*u
    assert not any(R)
    return C

def rows(cap):
    F, N, trees = {(1,0):1}, 0, 1
    for j in range(128):
        r = 1+3*(j.bit_count()%2)
        v = N+1
        F = insert(F,v,r,cap)
        trees *= v*comb(v+2*r,r)//(v+2*r)
        assert sum(c for (h,b),c in F.items() if b==0) == trees
        N += r
        if j+1 in (32,64,128):
            n = N//2
            for i in (n//3,n//2,2*n//3):
                yield ((j+1).bit_length()-1,N,i), reduced(F,N,i,cap)

def det(A):
    B = [r[:] for r in A]
    n, last, sign = len(B), 1, 1
    for k in range(n-1):
        if not B[k][k]:
            b = next((b for b in range(k+1,n) if B[b][k]),None)
            if b is None: return 0
            B[b],B[k] = B[k],B[b]
            sign = -sign
        pivot = B[k][k]
        for a in range(k+1,n):
            for b in range(k+1,n):
                B[a][b] = (pivot*B[a][b]-B[a][k]*B[k][b])//last
        last = pivot
    return sign*B[-1][-1]

def minor_stats(A):
    signs = [0,0,0]  # negative, zero, positive
    minlog = None
    for r in range(1,len(A)+1):
        for I in combinations(range(len(A)),r):
            u = det([[A[a][b] for b in I] for a in I])
            signs[(u>0)-(u<0)+1] += 1
            v = prod(A[a][a] for a in I)
            if u>0 and v>0:
                l = u.bit_length()-v.bit_length()
                l -= (u<<max(-l,0)) < (v<<max(l,0))
                minlog = l if minlog is None else min(minlog,l)
    return signs,minlog

def moments(C,m):
    common = reduce(gcd,C)
    C = [c//common for c in C]
    D = C[0]
    assert D>0
    # S_l is the Newton sum of (4*D*lambda)^l, with zero padding to m.
    E = [1]+[4**l*(C[l] if l<len(C) else 0)*D**(l-1) for l in range(1,9)]
    S = [m]
    for l in range(1,9):
        S.append(sum((-1)**(j-1)*E[j]*S[l-j] for j in range(1,l))
                 + (-1)**(l-1)*l*E[l])
    H = [[S[a+b] for b in range(5)] for a in range(5)]
    K = [[D*S[a+b+1]-S[a+b+2] for b in range(4)] for a in range(4)]
    diffs = [sum((-1)**j*comb(b,j)*S[a+j]*D**(b-j) for j in range(b+1))
             for a in range(9) for b in range(9-a)]
    return (minor_stats(H), minor_stats(K),
            (sum(v<0 for v in diffs),sum(v==0 for v in diffs),sum(v>0 for v in diffs)),
            10**6*S[1]//(m*D))

def isolate(C):
    # Exact Descartes bisection on beta=4*lambda in (0,1).
    # B are Bernstein control coefficients of beta^m C(-4/beta),
    # multiplied by m!. Variations bound the open-interval root count
    # and differ from it by an even number, with multiplicity.
    m = len(C)-1
    A = [(-4)**(m-j)*C[m-j] for j in range(m+1)]
    scale = reduce(gcd,A)
    A = [a//scale*factorial(j)*factorial(m-j) for j,a in enumerate(A)]
    B = [sum(comb(k,j)*A[j] for j in range(k+1)) for k in range(m+1)]
    endpoint = (B[0]==0, B[-1]==0)
    stack, leaves, midroots, unresolved = [(0,0,B)], [], [], []
    while stack:
        h,a,B = stack.pop()
        signs = [b>0 for b in B if b]
        V = sum(s!=t for s,t in zip(signs,signs[1:]))
        if V == 0: continue
        if V == 1:
            leaves.append((a,h))
            continue
        if h == 512:
            unresolved.append((a,h,V))
            continue
        L, R = [], []
        for l in range(m+1):
            L.append(B[0]<<(m-l))
            R.append(B[-1]<<(m-l))
            B = [x+y for x,y in zip(B,B[1:])]
        if L[-1]==0: midroots.append((2*a+1,h+1))
        stack.extend([(h+1,2*a+1,R[::-1]),(h+1,2*a,L)])
    return endpoint,leaves,midroots,unresolved

prefix = {}
for key,C in rows(16):
    k,N,i = key
    m = (N//2-i)//2
    prefix[key] = C
    print("MOMENT k,N,i,m",*key,m,
          "H(signs,minlog),K(signs,minlog),Hausdorff signs,floor(1e6*mean(4lambda))",
          moments(C,m),flush=True)

for key,C in rows(320):
    assert C[:len(prefix[key])] == prefix[key]
    k,N,i = key
    ep,leaves,mid,unresolved = isolate(C)
    print("FULL k,N,i,d,m",*key,N//2-i,len(C)-1,
          "endpoint flags,isolated open intervals,exact midroots,unresolved,max interval depth",
          ep,len(leaves),len(mid),len(unresolved),max((h for a,h in leaves),default=0),flush=True)
    if k==5 and i==26:
        print("Example isolating intervals (a/2^h,(a+1)/2^h), encoded as (a,h):",leaves,flush=True)
    if len(leaves)+len(mid)!=len(C)-1:
        print("FLAG primitive ascending C coefficients:",[v//reduce(gcd,C) for v in C],flush=True)
```
