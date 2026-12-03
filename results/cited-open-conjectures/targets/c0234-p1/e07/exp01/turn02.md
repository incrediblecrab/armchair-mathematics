```python
from math import comb
from collections import Counter
from sympy import Poly, ZZ, symbols

b = symbols("b")
B = Poly(b, b, domain=ZZ)
one = B**0
h, t = B+1, B+2
bad = [2,3,5,7,17,29,31,79,89,101,149,193,271,419,1063,1163,
       2129,3019,5101,146989,144393569,217624663,4734260057,
       10475139919,168687945407]

# N[j] = (b+2)^e[j] [z^j]c, computed without coefficient divisions.
e = [0,1,3,5,7,9]
N = [one]
for j in range(1,6):
    d = e[j]-1
    v = B*sum(comb(7,j-i)*N[i]*t**(d-e[i]) for i in range(j))
    for i in range(j):
        for k in range(j):
            if i+k in (j-1,j):
                v -= h*N[i]*N[k]*t**(d-e[i]-e[k])
    N.append(v)
K = t**9
C = [n*t**(9-d) for n,d in zip(N,e)]
assert [v.eval(2) for v in C] == [
    4**9, 11*4**9//4, 661*4**9//64, 9603*4**9//512,
    190185*4**9//16384, -4758315*4**9//131072]

# Proper part of B_matrix/A, multiplied by K, is
# X sum_{d=1}^6 r[d]/(Y-1)^d. Its Laurent moments alternate m[i],0.
r = [None] + [K*B*comb(6,d)-h*C[6-d] for d in range(1,7)]
m = [sum(comb(i,d-1)*r[d] for d in range(1,min(6,i+1)+1))
     for i in range(12)]

def det(M):
    M = [row[:] for row in M]
    last = one
    for j in range(len(M)-1):
        pivot = M[j][j]
        assert pivot
        for u in range(j+1,len(M)):
            for v in range(j+1,len(M)):
                M[u][v] = (pivot*M[u][v]-M[u][j]*M[j][v]).exquo(last)
        last = pivot
    return M[-1][-1]

# Nonzero leading Hankel minors are equivalent to linear Euclidean
# quotients at every peel. Parity splits them into these two blocks.
tests = [B,h,t]
for s in range(1,7):
    for shift in (0,1):
        tests.append(det([[m[i+j+shift] for j in range(s)] for i in range(s)]))
print("Hankel block degrees, interlaced:", [f.degree() for f in tests[3:]])
assert all(f.eval(2) for f in tests)

def replay(p, u):
    inv = lambda x: pow(int(x)%p,-1,p)
    # Construct A and P=B_matrix/X in ascending powers of Y.
    a = [(-1)**i*comb(6,i)%p for i in range(7)]
    cz = [int(f.eval(u)) * inv((u+2)**9) % p for f in C]
    cy = [sum(cz[j]*comb(j,i)*(-1)**(j-i) for j in range(i,6))%p
          for i in range(6)]
    v = [-(u+1)*x%p for x in cy]+[u]
    rev = []
    for j in range(13,0,-1):
        d = j//2
        if j & 1:
            w = v[d]*inv(a[d])%p
            v = [(x-w*y)%p for x,y in zip(v,a)]
            assert v.pop() == 0
        else:
            w = a[d]*inv(v[d-1])%p
            a = [(x-w*y)%p for x,y in zip(a,[0]+v)]
            assert a.pop() == 0
        assert w
        rev.append(w)
    assert a == [1] and not v
    w = rev[::-1]
    word = w + [x*(inv(u+1) if i%2==0 else u+1)%p for i,x in enumerate(w)]
    L,R = [0]*23,[0]*23
    seen = [set(),set()]
    for i,x in enumerate(word):
        a,fixed = (L,R) if i%2==0 else (R,L)
        a[0]=(a[0]+x)%p
        for j in range(2,23):
            rhs=R[0]*L[j-2] if j%4 in (2,3) else L[0]*R[j-2]
            a[j]=(rhs-fixed[j])%p
            if j==2 and i%2==0:
                L[1]=L[2]
        seen[i%2].add(tuple(a))
    assert not any(L+R) and [len(s) for s in seen] == [13,13]
    return tuple(w)

print("b=2 cross-check mod 11:", replay(11,2))
for p in bad:
    fs = [f.set_modulus(p) for f in tests]
    if any(f.is_zero for f in fs):
        print(p, "identically zero tests:", [i for i,f in enumerate(fs) if f.is_zero],
              flush=True)
        continue
    bound = sum(f.degree() for f in fs)
    u = next((x for x in range(min(p,bound+1))
              if all(int(f.eval(x))%p for f in fs)),None)
    if u is not None:
        w = replay(p,u)
        print(p, "b =", u, "equation (1) closed; all extensions covered", flush=True)
        continue
    assert p <= bound
    factors = {tuple(int(x)%p for x in g.monic().all_coeffs())
               for f in fs for g,_ in f.factor_list()[1]}
    hist = Counter(len(g)-1 for g in factors)
    deg = sum(d*n for d,n in hist.items())
    print(p, "excluded irreducible degrees:counts", sorted(hist.items()), flush=True)
    j=1
    while p**j <= deg:
        q=p**j
        print("  q =",q,"legal b =",q-sum(d*n for d,n in hist.items() if j%d==0))
        j+=1
    print("  all q >",deg,"have a legal b", flush=True)
```
