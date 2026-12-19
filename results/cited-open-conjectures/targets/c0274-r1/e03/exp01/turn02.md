```python
from itertools import combinations
from math import comb, factorial, prod
from fractions import Fraction
from time import monotonic
import numpy as np
from sympy import nextprime, primerange

# Rebuild the chamber sets; N and Q below are the flat-interval outputs of turn 1.
seed = "++++++++++----++++++-+-++--++++-+--+++++-+-++-++++-++--++----+--+-----"
ch = dict(zip(combinations(range(8), 4), (1 if c == "+" else -1 for c in seed), strict=True))
parent = (0,1,2,3,4,5,6,7,0,1)
def parity(a):
    return (-1)**sum(x > y for i,x in enumerate(a) for y in a[i+1:])
def base(a):
    a = tuple(parent[j] for j in a)
    return 0 if len(set(a)) < 4 else parity(a)*ch[tuple(sorted(a))]
def lift(a):
    if a[-1] == 10:
        return base(a[:-1])
    for j in range(5):
        h = base(a[:j]+a[j+1:])
        if h:
            return (-1)**(j+1)*h
    return 0
chi = {a:lift(a) for a in combinations(range(11),5)}
cocs = set()
for a in combinations(range(11),4):
    signs = [0 if j in a else parity(a+(j,))*chi[tuple(sorted(a+(j,)))] for j in range(11)]
    pos,neg = (sum(1<<j for j,s in enumerate(signs) if s==k) for k in (1,-1))
    if pos|neg:
        cocs.update(((pos,neg),(neg,pos)))
T,U = [],[]
for z in range(1024):
    y = z|1024
    cover = 0
    unbounded = False
    for pos,neg in cocs:
        if not (pos & ~y or neg & y):
            cover |= pos|neg
            unbounded |= not ((pos|neg)&1024)
    if cover == 2047:
        T.append(z)
        if unbounded:
            U.append(z)
assert (len(cocs),len(T),len(U)) == (422,313,228)

N = [(1023,20),(766,10),(509,10),(252,4)]
Q = [(1<<i,30 if i in (0,1,8,9) else 44) for i in range(10)]
d0 = (2,3,1,7,11,13,17,19,23,29)
d = [prod(q for i,q in enumerate(d0) if s>>i&1) for s in range(1024)]
L = prod(d0)
rhsden = prod(d[s]**(2*w) for s,w in N)
assert rhsden == prod(d[s]**(2*w) for s,w in Q)

# L^n clears the determinant coefficients. Each term in the Leibniz
# expansion has coefficient of absolute value <= 1, so ||P_S||_1 <= n!.
# rhsden clears N and Q, both of coefficient 1-norm <= 2^44.
# The larger bound also covers the individual factorizations tested below
# (at most 114 normalized linear factors, each of 1-norm <= 2).
clear = L**313 * rhsden
B = clear * (factorial(313)+factorial(228)) * 2**115

def setup(S):
    a = {s for s in S if not s&4}
    b = {s^4 for s in S if s&4}
    common = sorted(a&b)
    m = len(common)
    a = np.array(common+sorted(a-b), dtype=np.int64)
    b = np.array(common+sorted(set(b)-set(common)), dtype=np.int64)
    def augmented(i,j):
        return np.bitwise_xor.outer(i,np.concatenate((i,j[m:])))
    print("order, shared projected masks, exclusive sizes:",len(S),m,len(a)-m,len(b)-m)
    return m,augmented(a,b),augmented(b,a)

SU,ST = setup(U),setup(T)

def solve(idx,wt,m,p):
    H = wt[idx]
    n = len(H)
    det = 1
    inv = []
    for i in range(n):
        if not H[i,i]:
            k = np.flatnonzero(H[i+1:,i])
            if not len(k):
                return None
            j = i+1+int(k[0])
            H[[i,j]] = H[[j,i]]
            det = -det
        pivot = int(H[i,i])
        det = det*pivot%p
        inv.append(pow(pivot,-1,p))
        f = H[i+1:,i]*inv[-1]%p
        H[i+1:,i+1:] = (H[i+1:,i+1:] - f[:,None]*H[i,i+1:])%p
    R = H[m:,n:].copy()
    for i in reversed(range(m,n)):
        R[i-m] = R[i-m]*inv[i]%p
        R[:i-m] = (R[:i-m]-H[m:i,i,None]*R[i-m])%p
    return det,R

def mm(a,b,p):
    # At most eight products per dot sum, below signed int64 overflow.
    c = np.zeros((len(a),b.shape[1]),dtype=np.int64)
    for k in range(0,a.shape[1],8):
        c = (c+a[:,k:k+8]@b[k:k+8])%p
    return c

def det_I_minus_xH(H,p):
    n = len(H)
    if not np.any(H):
        return np.array([1],dtype=np.int64)
    H = H.copy()
    for k in range(n-2):
        if not np.any(H[k+2:,k]):
            continue
        if not H[k+1,k]:
            j = k+2+int(np.flatnonzero(H[k+2:,k])[0])
            H[[k+1,j]] = H[[j,k+1]]
            H[:,[k+1,j]] = H[:,[j,k+1]]
        f = H[k+2:,k]*pow(int(H[k+1,k]),-1,p)%p
        H[k+2:] = (H[k+2:]-f[:,None]*H[k+1])%p
        H[:,k+1] = (H[:,k+1]+mm(H[:,k+2:],f[:,None],p)[:,0])%p
    polys = [np.array([1],dtype=np.int64)]
    for i in range(n):
        a = np.zeros(i+2,dtype=np.int64)
        a[1:] = polys[-1]
        a[:-1] = (a[:-1]-H[i,i]*polys[-1])%p
        sub = 1
        for j in range(i-1,-1,-1):
            sub = sub*int(H[j+1,j])%p
            if not sub:
                break
            c = sub*int(H[j,i])%p
            a[:j+1] = (a[:j+1]-c*polys[j])%p
        polys.append(a)
    return np.trim_zeros(polys[-1][::-1],"b")

def linear(a,c,w,p):
    for _ in range(w):
        b = np.empty(len(a)+1,dtype=np.int64)
        b[:-1],b[-1] = a,0
        b[1:] = (b[1:]-c*a)%p
        a = b
    return a

def chamberpoly(spec,wt,p):
    m,i,j = spec
    X,Y = solve(i,wt,m,p),solve(j,wt,m,p)
    if X is None or Y is None:
        return None
    da,e = X
    db,f = Y
    # In A^{-1}C and D^{-1}C^T the m shared columns are coordinate
    # vectors. The Schur determinant therefore splits off (1-x)^m.
    H = mm(e,f,p) if len(e)<=len(f) else mm(f,e,p)
    return linear(det_I_minus_xH(H,p)*(da*db%p)%p,1,m,p)

def times_rhs(a,factors,p):
    for s,w in factors:
        c = pow(d[s]**2,-1,p)
        if s&4:
            a = linear(a,c,w,p)
        else:
            a = a*pow(1-c,w,p)%p
    return a

def same(a,b):
    return np.array_equal(np.trim_zeros(a,"b"),np.trim_zeros(b,"b"))
def ev(a,x,p):
    h = 0
    for c in reversed(a):
        h = (h*x+int(c))%p
    return h

def certify():
    modulus = 1
    cu = cf = 0
    skipped = []
    first = p = 1000000007
    count = 0
    shape_u = shape_f = True
    tic = monotonic()
    one = np.array([1],dtype=np.int64)
    while modulus <= 2*B:
        assert 8*(p-1)**2+p < 2**63
        wt = np.array([pow(h,-1,p) for h in d],dtype=np.int64)
        pu,pf = chamberpoly(SU,wt,p),chamberpoly(ST,wt,p)
        if pu is None or pf is None:
            skipped.append(p)
            p = int(nextprime(p))
            continue
        left,right = times_rhs(pu,Q,p),times_rhs(pf,N,p)
        if not same(left,right):
            nn,qq = times_rhs(one,N,p),times_rhs(one,Q,p)
            for t in range(2000):
                vals = [ev(a,t*t,p) for a in (pu,pf,nn,qq)]
                u,f,n,q = vals
                if f*q%p and (u*q-f*n)%p:
                    print("WITNESS p,t,PU,PF,N,Q,discrepancy",p,t,*vals,(u*q-f*n)%p)
                    return
            raise AssertionError("nonzero polynomial without a regular sample")
        shape_f &= same(pf,linear(pf[:1],1,114,p))
        shape_u &= same(pu,times_rhs(linear(pu[:1],1,70,p),N,p))
        if p == first:
            vals = [ev(a,4,p) for a in (pu,pf,times_rhs(one,N,p),times_rhs(one,Q,p))]
            print("independent reproduction at t=2:",vals,flush=True)
            assert vals == [407339996,100128076,741542033,487056002]
        inv = pow(modulus%p,-1,p)
        for_u = int(pu[0])*pow(L,228,p)%p
        for_f = int(pf[0])*pow(L,313,p)%p
        cu += modulus*((for_u-cu)*inv%p)
        cf += modulus*((for_f-cf)*inv%p)
        modulus *= p
        count += 1
        if count%100 == 0:
            print("primes certified, seconds:",count,round(monotonic()-tic,1),flush=True)
        last,p = p,int(nextprime(p))
    print("consecutive primes: first,last,number used,excluded:",first,last,count,skipped)
    print("bits of modulus and 2*coefficient bound:",modulus.bit_length(),(2*B).bit_length())
    print("exact cleared discrepancy: 0; exact individual shapes PF,PU:",shape_f,shape_u)
    # The normalized t=0 matrices are positive definite Gram matrices
    # with diagonal 1, so the two scaled constants lie in [1,L^n].
    assert 0 < cu <= L**228 and 0 < cf <= L**313
    cu,cf = Fraction(cu,L**228),Fraction(cf,L**313)
    qzero = prod((1-Fraction(1,d[s]**2))**w for s,w in Q if not s&4)
    print("exact P_U(0)*Q(0) == P_full(0):",cu*qzero==cf)
    for name,val in (("PU(0)",cu),("PF(0)",cf)):
        num,den = val.numerator,val.denominator
        factors = {}
        for ell in map(int,primerange(2,100)):
            e = 0
            while num%ell == 0:
                num //= ell
                e += 1
            while den%ell == 0:
                den //= ell
                e -= 1
            if e:
                factors[ell] = e
        print(name,"prime valuations:",factors,"remaining numerator/denominator:",num,den)
certify()
```
