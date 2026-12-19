```python
from random import Random
from sympy.polys.galoistools import gf_factor
from sympy.polys.domains import ZZ

def mul(f, g, p):
    s = [0]*(len(f)+len(g)-1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            s[i+j] += x*y
    return [x % p for x in s]

def peel(A, P, p):
    A, P, rev = A[:], P[:], []
    for j in range(19, 0, -1):
        dst, src = (P, A) if j % 2 else (A, [0]+P)
        if len(src) != len(dst) or not src[-1] or not dst[-1]:
            return None
        w = dst[-1]*pow(src[-1], -1, p) % p
        rev.append(w)
        dst[:] = [(a-w*b) % p for a,b in zip(dst,src)]
        assert dst.pop() == 0
    assert A == [1] and P == []
    return rev[::-1]

def verify(w, h, p, k):
    full = w + [x*(h if i%2 else pow(h,-1,p)) % p for i,x in enumerate(w)]
    assert len(full) == 38 and all(full)
    L, R = [0]*(k+1), [0]*(k+1)
    seen = [set(),set()]
    for t,x in enumerate(full):
        side = t % 2
        m,f = (R,L) if side else (L,R)
        m[0] = (m[0]+x) % p
        for i in range(2,k+1):
            v = R[0]*L[i-2] if i%4 >= 2 else L[0]*R[i-2]
            m[i] = (v-f[i]) % p
            if i == 2 and not side:
                L[1] = L[2]
        assert L[1] == L[2] and R[1] == 0
        assert all((L[i]+R[i]-(R[0]*L[i-2] if i%4 >= 2 else L[0]*R[i-2])) % p == 0
                   for i in range(2,k+1))
        seen[side].add(tuple(m))
    result = (not any(L) and not any(R), *(len(s) for s in seen))
    assert result == (True,19,19)
    return result

def mixed(p, budget):
    rng = Random(190034+p)
    tested = 0
    for attempt in range(1,budget+1):
        c = [rng.randrange(p) for _ in range(8)] + [1]
        b, h = rng.randrange(1,p), rng.randrange(1,p)
        P = [(-h*x)%p for x in c] + [b]
        F = [1] + mul(c,P,p)
        _, factors = gf_factor(F[::-1], p, ZZ)
        # Each distinct irreducible supplies one Frobenius orbit of nodes.
        parts = [([int(x) for x in f[::-1]], len(f)-1) for f,e in factors if len(f)<=10]
        subsets = [([1], ())]
        for f,d in parts:
            subsets += [(mul(A,f,p), ds+(d,)) for A,ds in subsets if len(A)-1+d <= 9]
        for A,ds in subsets:
            if len(A) != 10 or len(set(ds)) < 2:
                continue
            A = [v*pow(A[0],-1,p)%p for v in A]
            tested += 1
            w = peel(A,P,p)
            if w is not None:
                print("mixed success: p,attempt,divisors tested,orbit degrees =",p,attempt,tested,ds)
                print("A,c (low first),b,h =",A,c,b,h)
                print("half =",w,"replay k=33,34 =",[verify(w,h,p,k) for k in (33,34)],flush=True)
                return True
    print("mixed search: p,polynomials,divisors tested,successes =",p,budget,tested,0,flush=True)
    return False

def ternary_halves():
    # Multiply the shears directly, testing both h for each half with w1=w2=1.
    z = (0,)*10
    one = (1,)+z[1:]
    def axpy(a,x,b,shift):
        b = (0,)+b[:-1] if shift else b
        return tuple((v+x*u)%3 for v,u in zip(a,b))
    count,first = [0,0,0],[None,None,None]
    def visit(w,A,P,C,D):
        j = len(w)+1
        if j == 20:
            for h in (1,2):
                if all((P[i]+h*C[i])%3 == 0 for i in range(9)):
                    count[h] += 1
                    if first[h] is None:
                        first[h] = list(w)
            return
        for x in ((1,) if j<=2 else (1,2)):
            if j%2:
                visit(w+(x,),A,axpy(P,x,A,0),C,axpy(D,x,C,1))
            else:
                visit(w+(x,),axpy(A,x,P,1),P,axpy(C,x,D,0),D)
    visit((),one,z,z,one)
    print("F3 normalized halves tested:",2**17,"counts by h=1,2:",count[1:])
    for h in (1,2):
        if first[h] is not None:
            print("F3 h,half,replay =",h,first[h],[verify(first[h],h,3,k) for k in (33,34)])

for p,budget in ((3,750),(5,2500),(7,2500)):
    found = mixed(p,budget)
    if p == 3 and not found:
        ternary_halves()
```
