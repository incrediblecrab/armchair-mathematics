```python
from math import factorial, prod

R, G = 10, 96
N = G + 2*R - 1

def moment(n):
    p = [1]
    for h in range(1, n+1):
        q = n+1-h
        p = [h*p[0]] + [h*p[k] + q*p[k-1] for k in range(1, h)] + [q*p[-1]]
    return p

def evaluate(p, x):
    v = 0
    for a in reversed(p):
        v = v*x + a
    return v

m = [moment(n) for n in range(N+1)]
assert all(p == p[::-1] and sum(p) == (n+1)**n for n,p in enumerate(m))

# Evaluate all signed last-column cofactors at consecutive small integers.
# Applying fraction-free elimination to an appended identity matrix gives
# the bordered determinants with a unit vector as the final column.
samples = {}
for t in range((R-1)**2+2):
    v = [evaluate(p,t) for p in m[:2*R-1]]
    A = [[v[i+j] for j in range(R-1)] +
         [int(i == j) for j in range(R+1)] for i in range(R+1)]
    prev = 1
    for p in range(R-1):
        pivot = A[p][p]
        assert pivot > 0
        for i in range(p+1,R+1):
            u = A[i][p]
            for j in range(p+1,2*R):
                A[i][j] = (pivot*A[i][j] - u*A[p][j]) // prev
        prev = pivot
        r = p+2
        for e in (0,1):
            s = r-1+e
            for i in [*range(r-1),s]:
                degree = (r-1)**2+e-i
                if t <= degree:
                    samples.setdefault((r,e,i),[]).append(A[s][R-1+i])

def extrapolate(values, x):
    # Newton interpolation in the falling-factorial basis.
    coeff = []
    while values:
        q, rem = divmod(values[0], factorial(len(coeff)))
        assert rem == 0
        coeff.append(q)
        values = [b-a for a,b in zip(values,values[1:])]
    z = 0
    for j in reversed(range(len(coeff))):
        z = (x-j)*z + coeff[j]
    return z

total = zeros = 0
for r in range(2,R+1):
    topD = r*(r-1)+1+G
    bound = factorial(r)*(G+2*r)**topD
    width = (bound.bit_length()+1+7)//8
    B = 1 << (8*width)
    # Every coefficient is bounded in absolute value by the sum of
    # the unsigned Leibniz terms at t=1, which is at most bound < B/2.
    packed = [int.from_bytes(b''.join(c.to_bytes(width,'little') for c in p),'little')
              for p in m[:G+2*r]]
    checked = 0
    for e in (0,1):
        I = [*range(r-1),r-1+e]
        co = [extrapolate(samples[r,e,i],B) for i in I]
        for g in range(2,G+1):
            D = r*(r-1)+e+g
            z = sum(c*packed[i+r-1+g] for i,c in zip(I,co))
            mask = (1 << (8*width*(D+1))) - 1
            raw = (z & mask).to_bytes(width*(D+1),'little')
            coeff = []
            carry = 0
            for k in range(D+1):
                u = int.from_bytes(raw[k*width:(k+1)*width],'little') + carry
                c = (u+B//2) % B - B//2
                carry = (u-c)//B
                if c < 0:
                    print("NEGATIVE",dict(r=r,e=e,g=g,I=I,J=[*range(r-1),r-1+g],
                                          a_degree=D-k,b_degree=k,coefficient=c),flush=True)
                    raise SystemExit
                coeff.append(c)
            assert coeff == coeff[::-1] and evaluate(coeff,B) == z
            zeros += coeff.count(0)
            checked += D+1
            if r == 3 and g in (2,8):
                print("sample",r,e,g,"k=0,1,T-1:",coeff[0],coeff[1],coeff[2])
    total += checked
    print("r",r,"minors",2*(G-1),"coefficients",checked,"cumulative zeros",zeros,flush=True)
print("DONE", "minors",2*(R-1)*(G-1),"coefficients",total,"zeros",zeros)
```
