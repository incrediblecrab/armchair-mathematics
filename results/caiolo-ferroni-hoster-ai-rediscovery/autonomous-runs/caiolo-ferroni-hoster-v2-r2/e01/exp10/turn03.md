```python
from math import comb, prod
import sympy as s

x, z, a, b = s.symbols("x z a b")
L = a*x + b

# Exact test of the matrix criterion for interlacing preservers.
# For two rows k<l, (L M[k,j]+M[l,j]) runs left-to-right through
# these five types; any type may be absent, and the outer types may repeat.
P = [x*(L+1), (1+x)*L+x, L+x, L+1+x, L+1]
roots = [-(b+1)/a, -(b+1)/(a+1), -b/(a+1)]  # roots of P4,P3,P2
print("Adjacent linear-root gaps:", [s.factor(v-u) for u,v in zip(roots,roots[1:])])
print("P0 endpoints:", roots[0], 0)
print("P1(0):", P[1].subs(x,0))
for j,t in zip((4,3,2),roots):
    # For P3 use L=-1-x at its root to keep the sign certificate transparent.
    lj = {4:-1, 3:-1-x, 2:-x}[j]
    witness = s.expand((1+x)*lj+x)
    assert s.cancel((P[1]-witness).subs(x,t)) == 0
    print("P1 at root of P%d equals" % j, witness, "evaluated there")
assert s.expand(4*(1+x+x*x) - ((2*x+1)**2+3)) == 0

def kernel_H(q,N):
    row, H, K = [1], [[1]], [None,[1]]
    for n in range(1,N+1):
        row = [1]+[row[d-1]+q**d*row[d] for d in range(1,n)]+[1]
        if n>1:
            k=K[-1]
            K.append([-k[0]]+[q**(n-1)*k[j-1]-k[j] for j in range(1,n-1)]
                     +[q**(n-1)*k[-1]])
        h=[0]*n
        for d in range(1,n+1):
            for i,c in enumerate(K[d]):
                for j,v in enumerate(H[n-d]):
                    h[i+j]+=row[d]*c*v
        H.append(h)
    return H

def finite_words(weights,N):
    # First-letter refinement: descent costs x, tie costs 1+x, ascent costs 1.
    f = [[w] for w in weights]
    T = [[1]]
    for n in range(1,N+1):
        total = [sum(col) for col in zip(*f)] if f else [0]*n
        T.append(total)
        left = [0]*n
        nf = []
        for w,fi in zip(weights,f):
            right = [u-v for u,v in zip(total,left)]
            left = [u+v for u,v in zip(left,fi)]
            nf.append([w*(u+v) for u,v in zip(right+[0],[0]+left)])
        f=nf
    return T

# If b_i=(1-Q)Q^i, D_m(z)=prod_{0<=i<m}(1-b_i z), then [z^k]D_m
# is a polynomial in Q^m of degree <=k (finite q-binomial theorem).
# The word recurrence gives T_m=(1-x)D_m(xz)/(D_m(z)-xD_m(xz));
# hence [z^n]T_m also has degree <=n in Q^m. Interpolate at Q^m=0:
# this evaluates the infinite-alphabet limit exactly, without truncation error.
N=12
for q in (2,3,4,5):
    Q=s.Rational(1,q)
    hs=kernel_H(q,N)
    ts=[Q**m for m in range(N+1)]
    words=[finite_words([(1-Q)*Q**j for j in range(m)],N) for m in range(N+1)]
    fac=1
    for n in range(1,N+1):
        fac *= (q**n-1)//(q-1)
        w=[prod(-ts[j]/(ts[i]-ts[j]) for j in range(n+1) if j!=i)
           for i in range(n+1)]
        h=[fac*sum(w[i]*words[i][n][k] for i in range(n+1)) for k in range(n)]
        assert h==hs[n], (q,n)
    print("Infinite word limit times [n]_q! equals kernel H at every rank 1..%d, q=%d"%(N,q))
```
