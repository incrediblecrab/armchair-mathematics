```python
from collections import Counter
from functools import cache
from itertools import permutations, accumulate
from math import factorial, comb
from time import monotonic

# A factor list represents q^v * product_j (1-q^j)^e_j.
def factors(num, den):
    c = Counter(num)
    c.subtract(den)
    return tuple(sorted((j, e) for j, e in c.items() if e))

def merge(f, g):
    c = Counter(dict(f))
    c.update(dict(g))
    return tuple(sorted((j, e) for j, e in c.items() if e))

def triples(n, cap):
    return [(a, b, n-a-b) for a in range(min(n, cap), -1, -1)
            for b in range(min(a, n-a), -1, -1) if 0 <= n-a-b <= b]

def cells(shape):
    for i, w in enumerate(shape):
        for j in range(w):
            yield i, j, w-1-j, sum(u > j for u in shape[i+1:])

perms = [(s, (-1)**sum(s[i] > s[j] for i in range(3) for j in range(i+1, 3)))
         for s in permutations(range(3))]

def raw(r, mu, k, L):
    # Return [q^0,...,q^(L-1)] [s_(3^(2r))] J_mu(q,q^k).
    h, n = 2*r, 6*r
    # (2.5), restricted to h letters, followed by the h-variable
    # alternant: absolute sum of coefficients <= h! (2h)^n.
    b = (factorial(h)*(2*h)**n).bit_length()+2
    B = 1 << b
    bits = b*L
    mask = (1 << bits)-1

    def apply(x, v, f):
        if not x or v >= L:
            return 0
        x = (x << (b*v)) & mask
        for j, e in f:
            assert j > 0
            s = b*j
            if s >= bits:
                continue
            if e > 0:
                for _ in range(e):
                    x = (x - (x << s)) & mask
            else:
                for _ in range(-e):
                    z = s
                    while z < bits:
                        x = (x + (x << z)) & mask
                        z *= 2
        return x

    @cache
    def straight(cols):
        # Hook-content on A=1+q+...+q^(k-1), input is column heights.
        if cols[0] > k:
            return None
        shape = tuple(sum(c > i for c in cols) for i in range(cols[0]))
        box = list(cells(shape))
        return sum(i for i,j,a,l in box), factors(
            [k+j-i for i,j,a,l in box], [a+l+1 for i,j,a,l in box])

    @cache
    def elementary_product(js):
        if js[0] < 0 or js[-1] > k:
            return 0
        num, den = [], []
        for j in js:
            num.extend(range(k-j+1,k+1))
            den.extend(range(1,j+1))
        return apply(1, sum(j*(j-1)//2 for j in js), factors(num,den))

    def rhs(tau):
        # Branch s_rect[A*y3 + A*y2 + A*y1] through eta <= nu.
        # rect/nu rotated by 180 degrees is a straight shape.
        a, _, c = tau
        result = 0
        for v in triples(n-a, h):
            comp = tuple(h-z for z in reversed(v))
            sv = straight(comp)
            if sv is None:
                continue
            for u in triples(c,h):
                if any(x > y for x,y in zip(u,v)):
                    continue
                su = straight(u)
                if su is None:
                    continue
                skew = 0
                for s, sign in perms:
                    js = tuple(sorted(v[i]-u[s[i]]-i+s[i] for i in range(3)))
                    skew += sign*elementary_product(js)
                result += apply(skew & mask, su[0]+sv[0], merge(su[1],sv[1]))
        return result & mask

    @cache
    def psi(top, bot):
        # Equation (22) of the second paper.
        num, den = [], []
        for i,j,a,l in cells(bot):
            if top[i] == bot[i]:
                continue
            lt = sum(z > j for z in top[i+1:])
            if lt != l:
                continue
            at = top[i]-1-j
            num.extend((a+k*(l+1), at+1+k*l))
            den.extend((a+1+k*l, at+k*(l+1)))
        return factors(num,den)

    coeff = {}
    for tau in triples(n, min(n,3*k)):
        a,beta,c = tau
        if a < mu[0] or c > mu[2]:
            continue
        x = rhs(tau)
        for top,y in coeff.items():
            if not y or top[0] < a or top[2] > c:
                continue
            m = a+beta
            for j in range(max(top[2],m-top[0]), min(a,beta,top[1],m-top[1])+1):
                mid = (m-j,j)
                f = merge(psi(top,mid), psi(mid,(a,)))
                x -= apply(y,0,f)
        coeff[tau] = x & mask
        if tau == mu:
            break

    # Cauchy: [s_lambda] J_mu = c'_mu [P_mu(Y)] s_lambda[A Y].
    y = apply(coeff.get(mu,0),0,factors([a+1+k*l for _,_,a,l in cells(mu)],[]))
    out = []
    for _ in range(L):
        z = y & (B-1)
        if z >= B//2:
            z -= B
        out.append(z)
        y = (y-z) >> b
    return out

def normalize(f,n):
    for _ in range(n):
        f = list(accumulate(f))
    return f

def first(r):
    n = 6*r
    mu = (3*r+1,2*r,r-1)
    for k in (r+1,r+2):
        T = sum(a+k*(l+1) for _,_,a,l in cells(mu))
        f = raw(r,mu,k,T+1)
        z = normalize(f,n)
        D = T-n
        assert not any(z[D+1:]) and z[:D+1] == z[D::-1]
        supp = [i for i in range(D+1) if z[i]]
        lo,hi = supp[0],supp[-1]
        print("FULL",mu,"k",k,"D",D,"support endpoints",(lo,hi),
              "holes",hi-lo+1-len(supp),"lead",z[lo:lo+5],
              "min supported",min(z[i] for i in supp),
              "decreases_to_mid",sum(z[i]>z[i+1] for i in range(D//2)),
              "negative",[(i,z[i]) for i in supp if z[i]<0][:3],flush=True)

def second(r):
    n, p = 6*r, r-1
    mu = (3*r-1,2*r+1,r)
    S = p*(p+1)//2
    A = sum(a for _,_,a,_ in cells(mu))
    K = A+1
    # By (2.5), maj on mu' <= sum_i binom(mu_i,2)=A.
    # No aliasing: the first two blocks give [t^0]F and [t^1]F.
    f = raw(r,mu,K,2*K)
    f0,f1 = f[:K],f[K:]
    assert not any(f0[:S])
    g0 = f0[S:]
    x = f1[:]
    for j in range(1,p+1):
        for i,z in enumerate(g0):
            x[S-j+i] += z
    assert not any(x[:S])
    g1 = x[S:]
    def info(g):
        return [(i,z) for i,z in enumerate(g) if z]
    print("LAYERS",mu,"S",S,"G0",info(g0),"G1",info(g1),flush=True)
    for k in (r,r+1,r+2):
        # Exact below S+2k, using the quotient after removing the roots.
        v = (g0+[0]*(2*k))[:2*k]
        for j,z in enumerate(g1[:k]):
            v[k+j] += z
        for j in range(1,p+1):
            m = k-j
            v = [sum(v[max(0,i-m+1):i+1]) for i in range(2*k)]
        z = [0]*S+normalize(v,n-p)
        T = sum(a+k*(l+1) for _,_,a,l in cells(mu))
        direct = normalize(raw(r,mu,k,len(z)),n)
        assert direct == z
        print("WINDOW",mu,"k",k,"degrees", (S+k,S+2*k-1),
              "coeff",z[S+k:],"earlier_nonzero",info(z[:S+k]),flush=True)

start = monotonic()
for r in (3,4,5):
    first(r)
    second(r)
    print("completed r",r,"seconds",round(monotonic()-start,2),flush=True)
```
