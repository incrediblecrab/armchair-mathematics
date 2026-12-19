```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, groupby, permutations
from math import comb
from pathlib import Path

# Cross-check the marked quartic, including the two certified group sizes,
# against (8.1) at enough x-values to determine the entire polynomial.
pairs = tuple(combinations(range(5), 2))
perms = [(p, (-1)**sum(p[i] > p[j] for i, j in pairs))
         for p in permutations(range(5))]

def linear(A, c, t, degree):
    return [c*v + (t*A[i-1] if i else 0) for i, v in enumerate(A)
            if i <= degree] + ([t*A[-1]] if len(A) <= degree else [])

def direct(J, x):
    P = [[1]]
    for n in range(1, max(J)+5):
        row = [x]
        for h in range(1, n):
            row = linear(row, x+h, n-h, 4)
        P.append(row)
    result = 0
    for p, sign in perms:
        A = [1]
        for i, col in enumerate(p):
            B = P[i+J[col]]
            A = [sum(A[q]*B[k-q] for q in range(max(0,k+1-len(B)),
                                                   min(k+1,len(A))))
                 for k in range(min(5,len(A)+len(B)-1))]
        result += sign*(A[4] if len(A)>4 else 0)
    return result

def marked(J):
    @cache
    def R(k, u):
        if u < 0:
            return 0
        A = [comb(10, v) for v in range(u+1)]
        for i,j in pairs:
            dk = k[j]-k[i]
            A = linear(A, J[j]-J[i]+dk, -dk, u)
        return A[u]

    def shift(k, i, t):
        return k[:i]+(k[i]+t,)+k[i+1:]

    @cache
    def terminal(k, s):
        u = 4-s
        v = 2*R(k,u)
        for i, ki in enumerate(k):
            if ki and u >= 2:
                e = shift(k,i,1)
                v += 2*ki*(R(e,u-2)-R(k,u-2))
                if u >= 3:
                    v -= ki*(R(shift(k,i,2),u-3)-2*R(e,u-3)+R(k,u-3))
        assert v % 2 == 0
        return v//2

    factors = Counter(h for j in J for h in range(j))
    layers = [[0]*(sum(J)+1) for _ in range(5)]
    for s in range(5):
        for H in combinations_with_replacement(range(1,max(J)),s):
            mult = Counter(H)
            if any(m>factors[h] for h,m in mult.items()):
                continue
            dp = {(0,)*5:1}
            for h,g in groupby(reversed(H)):
                m = len(tuple(g))
                nd = defaultdict(int)
                for C in combinations([i for i in range(5) if J[i]>h],m):
                    for k,w in dp.items():
                        for mask in range(1<<m):
                            v, end = w, list(k)
                            for t,i in enumerate(C):
                                if mask>>t & 1:
                                    v *= J[i]-h+k[i]
                                    end[i] += 1
                                else:
                                    v *= -k[i]
                            if v:
                                nd[tuple(end)] += v
                dp = nd
            total = sum(v*terminal(k,s) for k,v in dp.items())
            if s >= 3:
                assert total > 0, (J,H,total)
            A = [total]
            for h,m in factors.items():
                for _ in range(m-mult[h]):
                    A = linear(A,h,1,sum(J))
            for q,v in enumerate(A):
                layers[s][q] += v
    return layers

for J in [(0,1,2,3,4), (1,2,3,4,5), (0,2,4,6,9), (2,3,5,7,9)]:
    layers = marked(J)
    poly = list(map(sum,zip(*layers)))
    S = 10+sum(J)
    for x in range(S+1):
        assert direct(J,x) == sum(v*x**q for q,v in enumerate(poly)), (J,x)
    nz = [(q,v) for q,v in enumerate(poly) if v]
    print("J",J,"number of interpolation checks",S+1,
          "lowest/highest (x degree, coefficient)",nz[0],nz[-1],
          "quartic at x=a=1 by mark count",tuple(map(sum,layers)))
    if J==(1,2,3,4,5):
        print("full quartic at a=1, ascending nonzero terms",nz)

for s,pos,zero in [
    (3,[21326,282623,1042723,1121673],[14374,265729,1236365,1591527]),
    (4,[36971,754315,4626009,10867311,8556295],
       [24229,699185,5412831,15179409,13827605])
]:
    print("marks, positive, zero:",s,sum(pos),sum(zero))

# Absolute l1 bound in the binomial basis for the signed 128-bit run:
# at most 10 branches per mark; each affine multiplication enlarges
# l1 by at most 12+2*13+8=46 (50 including the dual component).
bound = 11*10**4*50**14*3**8
assert bound < 2**127
print("signed arithmetic bound including check evaluation:",bound)

artifact = Path.cwd()/"sgs_rank5_2ursvvcm"/"groups"
if artifact.is_file() and not artifact.is_symlink() and not artifact.parent.is_symlink():
    artifact.unlink()
    if not any(artifact.parent.iterdir()):
        artifact.parent.rmdir()
```
