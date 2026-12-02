```python
from collections import defaultdict, Counter
from functools import cache
from itertools import combinations, permutations, product
from math import factorial, prod
import numpy as np
import sympy as sp

@cache
def parts(n, bound):
    if n == 0:
        return ((),)
    return tuple((j,)+p for j in range(min(n,bound),0,-1)
                 for p in parts(n-j,j))

def conj(p):
    return tuple(sum(i >= j for i in p) for j in range(1,p[0]+1))

def polynomial_mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j] += x*y
    return c

def ev(a,x):
    v = 0
    for c in reversed(a):
        v = v*x+c
    return v

# <h_alpha,p_rho>: assign each distinguishable cycle to a labeled block.
@cache
def cycle_assign(rho,alpha):
    if not rho:
        return int(not any(alpha))
    return sum(cycle_assign(rho[1:],alpha[:i]+(v-rho[0],)+alpha[i+1:])
               for i,v in enumerate(alpha) if v >= rho[0])

# <e_alpha,h_beta>: binary matrices with these margins.
@cache
def binary(beta,alpha):
    if not beta:
        return int(not any(alpha))
    value = 0
    for I in combinations(range(len(alpha)),beta[0]):
        if all(alpha[i] for i in I):
            value += binary(beta[1:],tuple(v-(i in I) for i,v in enumerate(alpha)))
    return value

def jing(mu,bits):
    # (4.2) as vertex operators: prepend m by applying
    # [u^m] H(Xu) f[X-(1-t)/u] to the already computed suffix.
    B = 1 << bits
    h = {():1}
    for m in reversed(mu):
        nxt = defaultdict(int)
        for beta,c in h.items():
            weights = [c]
            for j in range(len(beta)):
                weights.append(weights[-1]*(B-1))
            for r in product(*(range(v+1) for v in beta)):
                d = sum(r)
                k = len(r)-r.count(0)
                key = tuple(sorted([m+d]+[v-i for v,i in zip(beta,r) if v>i],
                                   reverse=True))
                nxt[key] += weights[k] << (bits*(d-k))
        h = nxt
    # Each step on h_beta has total coefficient l1 norm at most
    # prod(1+2*beta_i) <= 3^|beta|, so balanced decoding is exact.
    bound = 3**sum(i*m for i,m in enumerate(mu))
    assert 2*bound < B
    result = {}
    for beta,v in h.items():
        if beta[0] > 3 or not v:
            continue
        a = []
        while v:
            digit = v % B
            if digit >= B//2:
                digit -= B
            a.append(digit)
            v = (v-digit)//B
        assert sum(map(abs,a)) <= bound
        result[beta] = a
    return result

def dual_identity(s,B,A,F):
    roots = [(i,j) for i,j,_ in permutations((1,0,-1))]
    H = {(0,0):1}
    def mult(f,g):
        ans = defaultdict(int)
        for (i,j),a in f.items():
            for (p,q),b in g.items():
                ans[i+p,j+q] += a*b
        return ans
    for v in roots:
        for c in (1,B):
            H = mult(H,{(0,0):1,v:-c})
    L = dict.fromkeys(roots,1)
    HL = mult(H,L)
    h,r,u = H[0,0],HL[0,0],mult(HL,L)[0,0]

    @cache
    def G(n,j):
        if not 0 <= j <= n:
            return 0
        if j in (0,n):
            return 1
        return G(n-1,j)+B**(n-j)*G(n-1,j-1)

    @cache
    def weight(a,b,c):
        if c<0 or a>2*s:
            return 0
        total = 0
        for v in range(s+1):
            U = a+b-v
            if s<=U<=2*s and v<=a<=U:
                total += G(s,U-s)*G(s,v)*G(U-v,a-v)
        return total

    def moment(g):
        return sum(c*weight(*sorted((s-i,s-j,s+i+j),reverse=True))
                   for (i,j),c in g.items())

    assert (h*u-r*r)*ev(A,B) == ev(F,B)*(h*moment(HL)-r*moment(H))
    # Bound every coefficient of the cleared polynomial identity; hence
    # equality at B here implies equality as polynomials, not just at a point.
    Kbound = 12*(2**12)**2
    assert Kbound*(6*sum(map(abs,A)) + sum(F)*(s+1)*2**(4*s)) < B

def check(s):
    n = 3*s
    lam = (3,)*(s-1)+(2,1)
    mu = (2,)*s+(1,)*s
    allp = parts(n,n)
    shapes = [p for p in allp if p!=lam and all(
        sum(p[:i])<=sum(lam[:i]) for i in range(1,len(lam)+1))]+[lam]
    alpha = [conj(p) for p in shapes]
    C = np.array([[cycle_assign(r,a) for r in allp] for a in alpha],dtype=object)
    fact = factorial(n)
    weights = []
    for r in allp:
        centralizer = prod(j**k*factorial(k) for j,k in Counter(r).items())
        row = [fact//centralizer]+[0]*n
        for j in r:
            for d in range(n,j-1,-1):
                row[d] += row[d-j]
        weights.append(row)

    # At (q,t)=(t^2,t), <p_r,p_r> = z_r prod(1+t^r_i).
    # In the e-product Gram matrix the two omega signs cancel.
    gram = []
    for w in np.array(weights,dtype=object).T:
        M = (C*w) @ C.T
        assert not np.any(M % fact)
        gram.append(M//fact)

    F = [1]
    for i,row in enumerate(lam,1):
        for j in range(1,row+1):
            hook = 2*(row-j)+alpha[-1][j-1]-i+1
            F = polynomial_mul(F,[1]*hook)

    size = len(shapes)
    inv = sp.Matrix(gram[0][:-1,:-1].tolist()).inv()
    assert all(c.is_Integer for c in inv)
    inv = np.array(inv.tolist(),dtype=object).reshape(size-1,size-1)
    V = []
    for d in range(len(F)+n):
        f = F[d] if d<len(F) else 0
        rhs = gram[0][:-1,-1]*f
        for j in range(1,min(n,d)+1):
            if d-j<len(V):
                rhs = rhs + gram[j][:-1,:] @ V[d-j]
        if d<len(F):
            col = np.zeros(size,dtype=object)
            col[-1],col[:-1] = f,-(inv @ rhs)
            V.append(np.array([int(x) for x in col],dtype=object))
        else:
            assert not np.any(rhs)
    # V gives F*P_lambda in the triangular e_{nu'} basis.  The last
    # n zero residuals check exact polynomial orthogonality at every degree.
    bits = max(192,(3**sum(i*m for i,m in enumerate(mu))).bit_length()+96)
    Q = jing(mu,bits)
    A = []
    for k,a in enumerate(alpha):
        b = []
        for beta,w in Q.items():
            c = binary(beta,a)
            if c:
                b += [0]*max(0,len(w)-len(b))
                for i,x in enumerate(w):
                    b[i] += c*x
        v = polynomial_mul([int(col[k]) for col in V],b)
        A += [0]*max(0,len(v)-len(A))
        for i,x in enumerate(v):
            A[i] += x
    while A and A[-1]==0:
        A.pop()
    dual_identity(s,1<<bits,A,F)
    lo = next(i for i,x in enumerate(A) if x)
    D = len(A)-1
    print("independent primal (4.2) == dual polynomial:",s,
          "size",n,"Gram dimension",size,"support",(lo,D),
          "negative",sum(x<0 for x in A),"interior zeros",A[lo:].count(0),
          "coefficients at D-s,D-2s",(A[D-s],A[D-2*s]),flush=True)
    cycle_assign.cache_clear()
    binary.cache_clear()

for s in range(1,7):
    check(s)
```
