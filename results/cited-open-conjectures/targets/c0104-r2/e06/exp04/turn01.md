```python
from math import factorial, lcm, prod
from fractions import Fraction
from itertools import permutations

def test(k):
    N = k*k
    last = N + 2*k - 2
    L = lcm(*range(1, last))
    H = H2 = 0
    U, V = [], []
    for h in range(1, last):
        q = L // h
        H += q
        H2 += q*q
        n = h+1
        if n >= N:
            U.append(n*H - h*L)
            V.append(-(n*n*H2 - 2*n*H*L + h*L*L))
        if n == N+k-1:
            m, Sm, Tm, H2m = n, U[-1], -V[-1], H2

    # U,V encode the first and second log derivatives of the determinant
    # divided by its constant term, scaled by F and F^2 respectively.
    oldU = [0]*(len(U)+2)
    oldV = oldU[:]
    F = L
    for r in range(1, k):
        g = r*max(1, r-1)
        newU, newV = [], []
        for i in range(len(U)-2):
            n = N+i
            delta = U[i] - 2*U[i+1] + U[i+2]
            newU.append(2*r*U[i+1] + (n+r)*delta - g*oldU[i+2])
            newV.append(2*r*r*V[i+1] + r*(n+r)*(V[i]-2*V[i+1]+V[i+2])
                        - n*(n+r)*delta**2 - g*g*oldV[i+2])
        oldU, U, oldV, V = U, newU, V, newV
        F *= r

    d = k*(k-1)//2
    assert U[0]*L == F*(k*Sm+d*L)
    upper = k*Tm + d*(2*m*H2m + L*L)
    assert -V[0]*L**2 <= upper*F**2
    gap = U[0]**2 + V[0]
    ratio = Fraction(gap, 2*F**2)
    if k <= 5 or gap <= 0:
        detA = prod(factorial(j)*factorial(N+j-1) for j in range(k))
        coefficient = detA*ratio
        assert coefficient.denominator == 1
        if k <= 5:
            jets = []
            for n in range(N, last+1):
                a, b, c = 1, 0, 0
                for h in range(1, n):
                    a, b, c = h*a, h*b+(n-h)*a, h*c+(n-h)*b
                jets.append((a,b,c))
            direct = 0
            for p in permutations(range(k)):
                a, b, c = 1, 0, 0
                for i,j in enumerate(p):
                    e,f,g = jets[i+j]
                    a,b,c = a*e, a*f+b*e, a*g+b*f+c*e
                direct += (-1)**sum(p[i]>p[j] for i in range(k) for j in range(i+1,k))*c
            assert direct == coefficient
        print("k, coefficient:", k, coefficient, flush=True)
    loss = Fraction(-V[0], U[0]**2)
    return (gap>0)-(gap<0), loss

ranks = [*range(2, 33), 40, 48, 64]
results = [(k, *test(k)) for k in ranks]
print("positive ranks:", [k for k,s,_ in results if s>0])
print("floor(10000 * negative_log_curvature / squared_log_slope):",
      [(k, (10000*z.numerator)//z.denominator)
       for k,s,z in results if k in (2,3,4,8,16,32,40,48,64)])
print("curvature loss strictly decreasing across sampled ranks:",
      all(z > w for (_,_,z),(_,_,w) in zip(results, results[1:])))
```
