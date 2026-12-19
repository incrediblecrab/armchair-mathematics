```python
from itertools import combinations
from collections import Counter, deque

P = [None, (0,0,1), (2,0,1), (7,0,1), (1,1,1), (4,1,1),
     (11,1,1), (8,2,5), (77,7,17), (69,5,12)]
resolved = {(1,2,3):1, (1,5,7):-1, (1,6,8):1, (2,4,7):1,
            (2,6,9):-1, (3,4,8):-1, (3,5,9):1, (4,5,6):1, (7,8,9):1}

def det3(a,b,c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3] - b[(i+2)%3]*c[(i+1)%3])
               for i in range(3))

chi = {}
for I in combinations(range(1,11),4):
    if I[-1] == 10:
        J = I[:3]
        v = det3(*(P[j] for j in J))
        assert (v == 0) == (J in resolved)
        chi[I] = resolved[J] if not v else (v > 0) - (v < 0)
    else:
        chi[I] = 0

def bracket(I):
    if len(set(I)) != 4:
        return 0
    return chi[tuple(sorted(I))] * (-1)**sum(a>b for a,b in combinations(I,2))

for new, seq in [(11,(10,1,2,3)), (12,(11,-4,5,6))]:
    assert bracket(tuple(map(abs,seq)))
    for J in combinations(range(1,new),3):
        terms = [bracket(J+(abs(i),)) * (1 if i>0 else -1) for i in seq]
        chi[J+(new,)] = next((v for v in terms if v),0)

def bit(i):
    return 1 << (i-1)

def mask(I):
    return sum(map(bit,I))

E = (1<<12)-1
H = (1<<9)-1
bases = [mask(I) for I,v in chi.items() if v]
rk = [max((s & b).bit_count() for b in bases) for s in range(E+1)]
assert all(bool(v) == bool(mask(I) & ~H) for I,v in chi.items())

coc = set()
for J in combinations(range(1,13),3):
    signs = [bracket(J+(e,)) for e in range(1,13)]
    p = sum(1<<j for j,s in enumerate(signs) if s>0)
    n = sum(1<<j for j,s in enumerate(signs) if s<0)
    assert rk[E^(p|n)] == 3
    coc.update(((p,n),(n,p)))

# Every nonzero covector is a conformal composition of cocircuits.
faces = {(0,0)}
queue = deque(faces)
while queue:
    p,n = queue.popleft()
    for a,b in coc:
        if p&b or n&a:
            continue
        f = (p|a,n|b)
        if f not in faces:
            faces.add(f)
            queue.append(f)
faces.remove((0,0))
topes = sorted(p for p,n in faces if p|n == E)
print("bases, signed cocircuits, nonzero covectors, central topes:",
      len(bases),len(coc),len(faces),len(topes))

def submasks(A):
    B = A
    while True:
        yield B
        if not B:
            return
        B = (B-1)&A

def rhs_data(g):
    finite = E^g
    def r(s):
        return rk[s|g]-1
    data = []
    for K in submasks(finite):
        if K == finite:
            continue
        outside = finite^K
        if any(r(K|e) == r(K) for e in (bit(i) for i in range(1,13)) if e&outside):
            continue
        if any(r(K^e) < r(K) for e in (bit(i) for i in range(1,13)) if e&K):
            continue
        # Whitney subset expansion of the two characteristic polynomials.
        s = r(finite)-r(K)
        beta = (-1)**(s-1)*sum((-1)**A.bit_count()*(r(finite)-r(K|A))
                                for A in submasks(outside))
        d = K.bit_count()-r(K)
        mu = (-1)**d * sum((-1)**A.bit_count() for A in submasks(K)
                           if A.bit_count()+r(K^A)-r(K) == d)
        data.append((K,beta,mu))
    return sorted(data)

def bareiss(matrix):
    a = [row[:] for row in matrix]
    sign, prev = 1, 1
    for k in range(len(a)-1):
        if not a[k][k]:
            j = next((i for i in range(k+1,len(a)) if a[i][k]),None)
            if j is None:
                return 0
            a[k],a[j] = a[j],a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,len(a)):
            u = a[i][k]
            for j in range(k+1,len(a)):
                num = a[i][j]*pivot-u*a[k][j]
                a[i][j], rem = divmod(num,prev)
                assert rem == 0
            a[i][k] = 0
        prev = pivot
    return sign*a[-1][-1]

def bounded_block(gi):
    g = bit(gi)
    F = [t for t in topes if t&g]
    inf = [(a,b) for a,b in coc if not (a|b)&g]
    B = [t for t in F if not any((a&~t)==0 and (b&t)==0 for a,b in inf)]
    h = [[0]*len(B) for t in B]
    fv = Counter()
    for p,n in faces:
        if not p&g:
            continue
        z = E^(p|n)
        assert rk[z] == z.bit_count(), (gi,z)
        dim = 3-rk[z]
        incident = [i for i,t in enumerate(B) if not (p&~t or n&t)]
        if incident:
            fv[dim] += 1
            for i in incident:
                for j in incident:
                    h[i][j] += 3**dim
    S = [[x*(-2)**(B[i]^B[j]).bit_count() for j,x in enumerate(row)]
         for i,row in enumerate(h)]
    return len(F),B,S,tuple(fv[d] for d in range(4))

target = 1398101**15 * 21**21
print("RHS at q=2:",target)
for gi in range(1,10):
    data = rhs_data(bit(gi))
    assert data == [(0,15,1),(H^bit(gi),1,21)], data
    nF,B,S,fv = bounded_block(gi)
    D = bareiss(S)
    residual = abs(D)
    v7 = 0
    while residual and residual%7 == 0:
        residual //= 7
        v7 += 1
    print("g",gi,"feasible",nF,"bounded",len(B),"f-vector below bounded topes",fv,
          "trace",sum(S[i][i] for i in range(len(B))),
          "nonzero entries",sum(x!=0 for row in S for x in row),
          "v7",v7 if D else "infinite","det",D,"match",D==target,flush=True)
```
