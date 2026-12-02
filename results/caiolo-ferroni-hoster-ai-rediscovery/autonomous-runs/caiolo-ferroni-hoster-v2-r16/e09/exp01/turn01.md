```python
from functools import cache
from itertools import combinations, product
from fractions import Fraction
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

R, a, b, c, d, u = ring("a,b,c,d,u", ZZ)
one, zero = R.one, R.zero

@cache
def masks(r):
    return tuple(S for j in range(r) for S in combinations(range(1, r), j))

# Expand the defining inverse in ordinary flag counts f_S.
# In the reversed characteristic kernel, the last element of a
# Mobius chain is either the interval top or the last internal rank.
def reduced(r, S):
    m = S[-1] if S else 0
    return (0,)*m + ((-1)**(r+len(S)+1),)*(r-m)

@cache
def inverse_coeff(r, S):
    h = list(reduced(r, S))
    for k, j in enumerate(S):
        p = reduced(j, S[:k])
        q = inverse_coeff(r-j, tuple(v-j for v in S[k+1:]))
        for i, v in enumerate(p):
            for l, w in enumerate(q):
                h[i+l] += v*w
    return tuple(h)

def gamma(A, W1, W2, W3, W13):
    return A, W1+W2+W3-3*A, W13-W1-W3+A

def chow(A, B, C):
    return (A, 4*A+B, 6*A+2*B+C, 4*A+B, A)

cuts = ((), (1,), (2,), (3,), (1,3))
for S in masks(5):
    # Expand the product of Mobius numbers on a chain with forced cuts I.
    w = [(-1)**len(S) * int(set(I) <= set(S)) for I in cuts]
    assert inverse_coeff(5, S) == chow(*gamma(*w))
print("Defining inversion agrees on all 16 independent flag-count coefficients.")

# Store the ordinary flag counts of a factor by the internal ranks visited.
# In a truncated product, every proper flat still has its original coordinates.
@cache
def projections(r, s, S):
    terms = {}
    def visit(i, j0, k0, L, K):
        if i == len(S):
            key = (L, K)
            terms[key] = terms.get(key, 0) + 1
            return
        t = S[i]
        for j in range(max(j0, t-s), min(r, t-k0)+1):
            k = t-j
            visit(i+1, j, k,
                  L+((j,) if j0 < j < r else ()),
                  K+((k,) if k0 < k < s else ()))
    visit(0, 0, 0, (), ())
    return tuple((L, K, n) for (L, K), n in terms.items())

def truncsum(X, Y, rank):
    r, F = X
    s, J = Y
    assert rank <= r+s
    return rank, {S: sum((n*F[L]*J[K] for L, K, n in projections(r,s,S)), zero)
                  for S in masks(rank)}

def line(size):
    return 2, {(): one, (1,): size}

q = 2+u
@cache
def gauss(n, k):
    if k == 0 or k == n:
        return one
    return gauss(n-1,k-1) + q**k * gauss(n-1,k)

def pgflag(S):
    upper, value = 4, one
    for i in reversed(S):
        value = value * gauss(upper, i)
        upper = i
    return value

PG = 4, {S: pgflag(S) for S in masks(4)}
P = truncsum(line(2+a), line(2+b), 3)
Q = truncsum(P, line(2+c), 4)
M = truncsum(Q, line(2+d), 5)
N = truncsum(Q, PG, 5)
# Prior truncation to rank five does not change any final proper flat.
J = truncsum(M, PG, 5)

def flagweights(F):
    return tuple(sum(((-1)**len(S)*v for S,v in F.items() if set(I)<=set(S)), zero)
                 for I in cuts)

def coeff_bound(num, den):
    if any(v <= 0 for v in den.values()):
        return None
    h = min(Fraction(int(num.get(k,0)), int(v)) for k,v in den.items())
    test = h.denominator*num - h.numerator*den
    return str(h) if all(v >= 0 for v in test.values()) else None

def test(name, lattice, with_d, with_q):
    F = lattice[1]
    W = flagweights(F)
    A, w1, w2, w3, w13 = W
    _, B, C = gamma(*W)
    D = w1*w3-A*w13
    disc = B**2-4*A*C
    b1,b2,b3 = (w-A for w in W[1:4])
    assert disc == (b1-b3)**2+b2*(2*b1+2*b3+b2)+4*D
    constant = (0,)*5
    print("\n", name)
    for label, pol in (("W1 W3 - A W13",D), ("B^2 - 4AC",disc)):
        print(label, "shifted monomials",len(pol),"negative",sum(v<0 for v in pol.values()),
              "constant",pol.get(constant,0),"min nonzero coefficient",min(pol.values()))
    print("coefficientwise lower bounds: W1 W3/(A W13), B^2/(4AC):",
          coeff_bound(w1*w3,A*w13), coeff_bound(B**2,4*A*C))
    w0 = tuple(int(v.get(constant,0)) for v in W)
    print("all sizes/orders 2: W, H*, ratios W1/A and W13/W3:",
          w0, chow(*gamma(*w0)), Fraction(w0[1],w0[0]), Fraction(w0[4],w0[3]))

    # Specialize q first. The remaining four variables are separately affine.
    grid = (2,3,5,16,256,65536,2**48)
    orders = (2,3,8,64,256,65536) if with_q else (2,)
    best = [None,None,None]
    counts = [0,0,0,0]
    for order in orders:
        terms = {}
        for j, pol in enumerate(W):
            for e, v in pol.items():
                key = tuple(i for i,k in enumerate(e[:4]) if k)
                assert max(e[:4]) <= 1
                row = terms.setdefault(key,[0]*5)
                row[j] += int(v)*(order-2)**e[4]
        for aa,bb,cc,dd in product(grid,grid,grid,grid if with_d else (2,)):
            if aa > bb:
                continue
            pars = (aa,bb,cc,dd,order)
            y = tuple(i-2 for i in pars[:4])
            mon = {():1}
            for k in sorted(terms,key=len):
                if k:
                    v=1
                    for i in k:
                        v *= y[i]
                    mon[k]=v
            vals = tuple(sum(mon[k]*row[i] for k,row in terms.items()) for i in range(5))
            A1,x1,x2,x3,x13 = vals
            _,B1,C1 = gamma(*vals)
            D1 = x1*x3-A1*x13
            disc1 = B1*B1-4*A1*C1
            counts[0]+=1
            counts[1]+=D1<0
            counts[2]+=D1==0
            counts[3]+=disc1<0
            scores=(Fraction(x1*x3,A1*x13),Fraction(B1*B1,4*A1*C1),
                    Fraction(B1*B1,4*A1*C1) if D1<0 else None)
            for i,score in enumerate(scores):
                if score is not None and (best[i] is None or score<best[i][0]):
                    best[i]=(score,pars,vals,D1,disc1)
    print("grid counts [tested, D<0, D=0, discriminant<0]:",counts)
    for label, rec in zip(("min flag ratio","min discriminant ratio","min discriminant ratio where D<0"),best):
        if rec is not None:
            score,pars,vals,D1,disc1=rec
            print(label,str(score),"at (a,b,c,d,q)",pars,"W",vals,"D",D1,"discriminant",disc1)

test("T5(Q + U2,d)",M,True,False)
test("T5(Q + PG(3,q))",N,False,True)
test("T5(Q + U2,d + PG(3,q))",J,True,True)
```
