```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import factorial, prod
import sympy as S

q, t = S.symbols("q t")

@cache
def parts(n, cap):
    if not n:
        return ((),)
    return tuple((i,)+u for i in range(min(n,cap),0,-1)
                 for u in parts(n-i,i))

@cache
def injective(beta):
    # prod_r m_r(beta)! m_beta in power sums, by excluding repeated indices.
    if not beta:
        return {():1}
    a, rest = beta[0], beta[1:]
    out = Counter()
    for rho,v in injective(rest).items():
        out[tuple(sorted((a,)+rho, reverse=True))] += v
    for i,b in enumerate(rest):
        z = tuple(sorted(rest[:i]+(a+b,)+rest[i+1:], reverse=True))
        out.subtract(injective(z))
    return {rho:v for rho,v in out.items() if v}

@cache
def power_monomial(rho,w):
    if not rho:
        return int(not any(w))
    a = rho[0]
    return sum(power_monomial(rho[1:],w[:i]+(b-a,)+w[i+1:])
               for i,b in enumerate(w) if b >= a)

@cache
def character(rho,sigma):
    d = len(sigma)
    ans = 0
    for pi in permutations(range(d)):
        w = tuple(sigma[i]-i+pi[i] for i in range(d))
        if min(w) >= 0:
            inv = sum(pi[i]>pi[j] for i in range(d) for j in range(i+1,d))
            ans += (-1)**inv * power_monomial(rho,w)
    return ans

@cache
def hall_transform(beta,sigma):
    # n! [s_sigma] m_beta[(1-t)X] as a polynomial in t.
    n = sum(beta)
    out = Counter()
    scale = factorial(n)//prod(factorial(e) for e in Counter(beta).values())
    for rho,v in injective(beta).items():
        z = scale*v*character(rho,sigma)
        if z:
            p = Counter({0:z})
            for a in rho:
                p.subtract({j+a:b for j,b in p.items()})
            out.update(p)
    return {h:b for h,b in out.items() if b}

def diagram(a):
    return [(i,j) for i,r in enumerate(a) for j in range(r)]

def height(a,j):
    return sum(r>j for r in a)

def hhl_J_schur(shape,sigma):
    # (2.3)-(2.4), independent of the P-branching calculation.
    ds = diagram(shape)
    index = {x:i for i,x in enumerate(ds)}
    n = len(ds)
    nt = sum(i*r for i,r in enumerate(shape))
    bottom, triples, desc = [], [], []
    for u,(i,j) in enumerate(ds):
        if i:
            w = index[i-1,j]
            desc.append((u,w,height(shape,j)-i))
        for jj in range(j+1,shape[i]):
            v = index[i,jj]
            if i:
                triples.append((u,v,w))
            else:
                bottom.append((u,v))
    J = Counter()
    for beta in parts(n,n):
        transform = hall_transform(beta,sigma)
        if not transform:
            continue
        H = Counter()
        weights, word = list(beta), [0]*n
        def visit(i):
            if i == n:
                inv = sum(word[u]>word[v] for u,v in bottom)
                inv += sum((word[u]>word[v])^(word[u]>word[w])^(word[v]>word[w])
                           for u,v,w in triples)
                maj = sum(d for u,w,d in desc if word[u]>word[w])
                H[inv,nt-maj] += 1
                return
            for z,c in enumerate(weights):
                if c:
                    word[i] = z
                    weights[z] -= 1
                    visit(i+1)
                    weights[z] += 1
        visit(0)
        for (a,b),c in H.items():
            for e,v in transform.items():
                J[a,b+e] += c*v
    assert all(v % factorial(n) == 0 for v in J.values())
    return S.Poly.from_dict({ij:v//factorial(n) for ij,v in J.items() if v},
                            (q,t),domain=S.ZZ).as_expr()

def uv(a,i,j):
    arm, leg = a[i]-1-j,height(a,j)-1-i
    return 1-q**arm*t**(leg+1), 1-q**(arm+1)*t**leg

def cprime(a):
    return prod(uv(a,i,j)[1] for i,j in diagram(a))

def b(a,i,j):
    u,v = uv(a,i,j)
    return u/v

def column_b(a,j):
    return prod(b(a,i,j) for i in range(height(a,j)))

previous = {
    4: -(q-t)*(t-1)**4*(t+1)*(q*t**2-1)*(q*t**3-1)*(q**2*t-1)**2*(q**2*t+1)*(q**2*t**3-1),
    3: (q-t)**2*(t-1)**4*(t+1)*(q*t**2-1)**2*(q**2*t**3-1)*(q**3*t-1)*(q**2*t**2+q*t+1),
    2: (q+1)**2*(q-t)**2*(t-1)**4*(q*t**2-1)**3*(q**2*t**3-1)*(q**2*t**2+q*t+1)
}
for tau,sigma in [((3,2),(2,1,1)),((4,3,2),(3,3,2))]:
    for i,r in enumerate(tau):
        xi = tau[:i]+(r-1,)+tau[i+1:]
        J = hhl_J_schur(xi,sigma)
        Q = S.factor((q-t)*cprime(tau)*column_b(tau,r-1)*J
                     /(cprime(xi)*column_b(xi,r-1)))
        print("tau,corner,xi:",tau,r,xi,"\n[s_sigma] J_xi =",S.factor(J),
              "\nQ =",Q,flush=True)
        if len(tau)==3:
            assert S.cancel(Q-previous[r]) == 0
        else:
            print("(1-qt) Q =",S.factor((1-q*t)*Q),flush=True)
    # When m=sigma_1 the skew Schur branch loses exactly this straight
    # shape: s_1 s_sigma - s_{(sigma_1+1,sigma_2,...)}.
    extra = (sigma[0]+1,)+sigma[1:]
    Jextra = (prod(uv(tau,i,j)[0] for i,j in diagram(tau))
              if extra==tau else hhl_J_schur(tau,extra))
    print("attached boundary: tau, extra, [s_extra]J_tau =",
          tau,extra,S.factor(Jextra),flush=True)
```
