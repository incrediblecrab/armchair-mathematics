```python
# Compute the first surviving terms of the central coefficient, not just
# of the specialization at a=b=1. All series coefficients are rational.
import sympy as S
from itertools import permutations
from math import comb, factorial

K = 5
r, n = S.symbols("r n")
one = S.Integer(1)
M = 2*(K+1)

# At t=exp(v), z=w exp(v/2), the centered factor divided by n is
# D(v)+w/n, with r=h/n. The one omission contributes sum_h 1/(n D).
D = [(2*r-1 if k % 2 else one)/(2**k*factorial(k)) for k in range(M+1)]
L, H = [S.Integer(0)], [one]
for k in range(1, M+1):
    L.append(S.expand(D[k] - sum(j*L[j]*D[k-j] for j in range(1,k))/k))
    H.append(S.expand(-sum(D[j]*H[k-j] for j in range(1,k+1))))

# Sum each polynomial in h/n over 1 <= h < n by Faulhaber's formula.
B = [(-one/2 if k == 1 else S.bernoulli(k)) for k in range(M+1)]
mom = [n-1] + [
    sum(comb(j+1,k)*B[k]*n**(1-k) for k in range(j+1))/(j+1)
    for j in range(1,M+1)
]
def summed(poly, divisor):
    v = sum(c*mom[j] for (j,), c in S.Poly(poly,r).terms())/divisor
    return [(int(t.as_powers_dict().get(n,0)), c)
            for t,c in S.expand(v).as_coefficients_dict().items() if c]

logtab = [summed(L[2*m],1) for m in range(K+2)]
omittab = [summed(H[2*m],n) for m in range(K+1)]

# y=1/N, n=N+s, v=i*u/sqrt(N), U=u^2.
def substitute(tab, s, U):
    a = [0]*(K+1)
    for m, row in enumerate(tab):
        for power,c in row:
            for k in range(max(0,m-power),K+1):
                j = k-m+power
                a[k] += c*(-U)**m * S.binomial(power,j)*s**j
    return a

def mul(a,b):
    return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(K+1)]

perms = []
for pi in permutations(range(3)):
    shifts = tuple(i+(0,1,4)[j] for i,j in zip((0,1,3),pi))
    odd = sum(pi[i]>pi[j] for i in range(3) for j in range(i+1,3)) % 2
    perms.append((shifts,odd))

# After removing exp(-U/4), the order-k polynomial in U has degree <= 2k.
# Integrate it exactly: normalized Gaussian moments are (2j)!/j!.
nodes = range(2*K+1)
weights = S.Matrix([[u**j for u in nodes] for j in nodes]).inv() * S.Matrix(
    [S.Rational(factorial(2*j),factorial(j)) for j in nodes])
for eta in (S.Integer(0), one/2):  # distance of p from the exact midpoint
    E, O = [[0]*(K+1) for _ in range(2)]
    for U, weight in zip(nodes,weights):
        logs, omits = {}, {}
        for s in {s for shifts,_ in perms for s in shifts}:
            logs[s] = substitute(logtab,s,U)
            assert logs[s][0] == -S.Rational(U,12)
            for k in range(1,K+1):
                # (N+s-1)log(1+s/N)-s from the factor n^(n-1).
                logs[s][k] += (-1)**(k+1)*(S.Rational(s**(k+1),k*(k+1))
                                           - S.Rational(s**k,k))
            omits[s] = substitute(omittab,s,U)
        phase = [(-U*eta**2)**k/factorial(2*k) for k in range(K+1)]
        for shifts,odd in perms:
            log = list(map(sum,zip(*(logs[s] for s in shifts))))
            omit = list(map(sum,zip(*(omits[s] for s in shifts))))
            exp = [one]
            for k in range(1,K+1):
                exp.append(sum(j*log[j]*exp[k-j] for j in range(1,k+1))/k)
            val = mul(mul(exp,omit),phase)
            dest = O if odd else E
            for k in range(K+1):
                dest[k] += weight*val[k]
    diff = [e-o for e,o in zip(E,O)]
    total = [e+o for e,o in zip(E,O)]
    ratio = []
    for k in range(K+1):
        ratio.append((diff[k]-sum(total[j]*ratio[k-j] for j in range(1,k+1)))/total[0])
    print("midpoint offset:",eta)
    print("E-O divided by e^9 N^(3N+6)/sqrt(pi N), orders 0..5:",diff)
    print("(E-O)/(E+O), orders 0..5:",ratio)
```
