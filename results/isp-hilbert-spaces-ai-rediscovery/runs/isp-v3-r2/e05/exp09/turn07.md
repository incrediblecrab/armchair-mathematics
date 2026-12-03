```python
from itertools import product
from mpmath import iv

def section(n):
    C = [[iv.mpf(1)]]
    for j in range(n.bit_length()-1, 0, -1):
        d = len(C)
        c = iv.mpf(1) / (4**(1 << j))
        B = [[iv.mpf(0) for _ in range(2*d)] for _ in range(2*d)]
        for a in range(d):
            B[2*a][2*a] = B[2*a+1][2*a] = iv.mpf(1)
            B[2*a+1][2*a+1] = iv.mpf(-1)
            for b in range(d):
                B[2*a][2*b+1] = c*C[a][b] - int(a == b)
        C = B
    return C

def positive(M):
    # Interval LDL on the lower triangle. A strictly negative first failing
    # pivot certifies a negative quadratic form, not just non-strictness.
    h = [[M[i,j] for j in range(i+1)] for i in range(M.rows)]
    for j in range(len(h)):
        p = h[j][j]
        if p < 0:
            return False
        assert p > 0, ("undecided pivot", j)
        for i in range(j+1,len(h)):
            t = h[i][j]/p
            for b in range(j+1,i+1):
                h[i][b] -= t*h[b][j]
    return True

def prep(n):
    iv.dps = 18*n + 80
    m = 2*n
    k = m.bit_length()-1
    c = iv.mpf(0)
    for _ in range(k-1):
        s, c = iv.sqrt((1-c)/2), iv.sqrt((1+c)/2)
    eta = iv.mpc(c,s)
    phase = [iv.mpc(1,0)]
    for j in range(1,2*m):
        phase.append(phase[-1]*eta)
    w = [4**sum((k-l)*(1<<l) for l in range(k) if j & (1<<l)) for j in range(n)]
    A = section(n)
    d = 2*n
    Ac = iv.zeros(d)
    W = iv.zeros(d)
    for i in range(d):
        W[i,i] = 1+i%n
        for j in range(d):
            if i//n == j//n:
                Ac[i,j] = A[i%n][j%n]/4
    def graph(signs):
        a = [sum((signs[s]*phase[(s*(1-2*j))%(2*m)] for s in range(m)),
                 iv.mpc(0,0))/m for j in range(m)]
        Y = [[(a[(i-j)%m] + 4**n*a[(i+n-j)%m])*w[i]/(2*m*w[j])
              for j in range(n)] for i in range(n)]
        for l in range(k-1):
            b = 1 << l
            for i in range(n):
                if not i&b:
                    for j in range(n):
                        Y[i][j] += Y[i+b][j]
            for j in range(n):
                if j&b:
                    for i in range(n):
                        Y[i][j] -= Y[i][j-b]
        X = iv.zeros(d)
        for i in range(n):
            for j in range(n):
                z = Y[i][j]
                X[i,j] = X[i+n,j+n] = z.real
                X[i+n,j] = z.imag
                X[i,j+n] = -z.imag
        I = iv.eye(d)
        L, R, D = I+X*X.T, I+X.T*X, Ac-X*X
        def below_leak(u):
            u = iv.mpf(u)
            H = iv.zeros(2*d)
            for i in range(d):
                for j in range(i+1):
                    H[i,j], H[i+d,j+d] = u*L[i,j], u*R[i,j]
                for j in range(d):
                    H[i+d,j] = D[j,i]
            return positive(H)
        def check_pins(pin,comp):
            for B,(lo,hi) in ((W+X.T*W*X,pin),(L,comp)):
                for value,expected in ((lo,False),(hi,True)):
                    H = B.copy()
                    H[0,0] -= 1/iv.mpf(value)
                    assert positive(H) == expected
        return below_leak, check_pins
    return graph

g = prep(4)
for tail in product((1,-1),repeat=7):
    below,_ = g((1,)+tail)
    assert not below("0.45167891")
print("Every 8-to-4 compressed root has leakage strictly above 0.45167891.",flush=True)

for n,pattern,leak,pin,comp in (
    (4,"+---",("0.45167891","0.45167892"),("0.25375857","0.25375858"),("0.49387548","0.49387549")),
    (8,"++++------------",("0.02296046","0.02296049"),("0.20129273","0.20129276"),("0.49920485","0.49920489")),
    (16,"+",("0.54228332","0.54228335"),("0.13694884","0.13694888"),("0.52078593","0.52078597")),
    (32,"+",("0.98851433","0.98851438"),("0.06323569","0.06323574"),("0.46602750","0.46602756")),
):
    g = prep(n)
    below,check_pins = g([1 if pattern[s%len(pattern)]=="+" else -1 for s in range(2*n)])
    assert not below(leak[0]) and below(leak[1])
    check_pins(pin,comp)
    print("Certified open intervals:",n,pattern,"leak",leak,"pin",pin,"comp",comp,flush=True)
```
