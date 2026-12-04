```python
from math import factorial
from sympy import bernoulli

# Directed fixed-point intervals: (a,b) represents [a/T,b/T].
bits, N = 1800, 128
T = 1 << bits
one = (T, T)

def up(a, b):
    return -((-a) // b)

def sub(x, y):
    return x[0]-y[1], x[1]-y[0]

def mul(x, y):
    p = [a*b for a in x for b in y]
    return min(p) >> bits, up(max(p), T)

def div(x, y):
    a,b = x
    c,d = y
    assert c > 0
    return (a << bits)//(d if a >= 0 else c), up(b << bits, c if b >= 0 else d)

def atan_inv(q):
    l,u,k,p = 0,0,0,q
    while (2*k+1)*p < T:
        d = (2*k+1)*p
        if k % 2:
            l,u = l-up(T,d), u-T//d
        else:
            l,u = l+T//d, u+up(T,d)
        k,p = k+1,p*q*q
    return l-1,u+1  # alternating-series remainder

a,b = atan_inv(5)
c,d = atan_inv(239)
pl,pu = 16*a-4*d,16*b-4*c

def reduced_log(x, y):
    assert y <= x <= 2*y
    tl,tu = (T*(x-y))//(x+y), up(T*(x-y), x+y)
    ql,qu = tl*tl >> bits, up(tu*tu,T)
    l,u = 0,0
    M = bits//3+4
    for k in range(M):
        l += 2*tl//(2*k+1)
        u += up(2*tu,2*k+1)
        tl,tu = tl*ql >> bits, up(tu*qu,T)
    # Exact unrounded tail <= 2*(1/3)^(2M+1)/(1-1/9) < 1/T.
    return l,u+1

l2,u2 = reduced_log(2,1)

def log_fixed(x):
    k = x.bit_length()-1-bits
    assert k >= 0
    l,u = reduced_log(x,T << k)
    return l+k*l2,u+k*u2

H = []
for j in range(1,N+1):
    s = 2*j
    p,q = bernoulli(s).as_numer_denom()
    num = abs(int(p))*(s-1)*2**s
    den = int(q)*8*s*s*factorial(s)
    top = den << (bits*(s+1))
    xl,xu = top//(num*pu**s), up(top,num*pl**s)
    H.append((log_fixed(xl)[0], log_fixed(xu)[1]))
assert all(l < u and (u-l).bit_length() < 30 for l,u in H)

# Test K(c)_{ij}=(h_i+h_j-2c)/(2i+2j-1), with 1-based nodes.
# Cayley transform f_i=(h_i-c-1)/(h_i-c+1) gives a congruent
# Schur matrix (1-f_i*f_j)/(2i+2j-1), up to a positive factor.
# At pivot a first normalize t_i=(f_i-f_a)/(1-f_a*f_i).
# Since t_a=0, the Schur complement is diag(b_i)*G_new*diag(b_i)
# with b_i=(2i-2a)/(2i+2a-1) and new samples t_i/b_i.
def classify(n, m, D):
    C = (m*T//D,up(m*T,D))
    F = []
    for h in H[:n]:
        x = sub(h,C)
        F.append(div(sub(x,one),(x[0]+T,x[1]+T)))
    for a in range(1,n+1):
        if any(l > T or u < -T for l,u in F):
            return -1  # negative diagonal after invertible congruences
        if not all(-T < l <= u < T for l,u in F):
            return 0   # enclosure inconclusive; never treat as failure
        g = F[0]
        Fnew = []
        for i,f in enumerate(F[1:],a+1):
            l,u = div(sub(f,g),sub(one,mul(f,g)))
            p,q = 2*i+2*a-1,2*(i-a)
            Fnew.append((p*l//q,up(p*u,q)))
        F = Fnew
    return 1

D = 10**8
for n in (8,16,32,64,128):
    lo,hi = 0,2*D
    assert classify(n,lo,D) == 1 and classify(n,hi,D) == -1
    while hi-lo > 1:
        m = (lo+hi)//2
        sig = classify(n,m,D)
        assert sig != 0, (n,m,"insufficient precision")
        if sig == 1:
            lo = m
        else:
            hi = m
    print(f"N={n}: K(0) positive definite; {lo}/{D} < c_max < {hi}/{D}", flush=True)
```
