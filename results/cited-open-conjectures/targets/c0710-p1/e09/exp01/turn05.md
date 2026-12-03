```python
from itertools import combinations
from functools import reduce
from math import gcd, isqrt, prod
import numpy as np
from sympy import factorint

# Search for independent rational degree-two divisor classes on the two
# remaining genus-two Jacobians. A lower bound >= 2 obstructs ordinary
# rank-<genus Chabauty, but does not exclude progressions.
def insert(B, z):
    while z:
        k = z.bit_length()-1
        if k not in B:
            B[k] = z
            return True
        z ^= B[k]
    return False

def square(n):
    return n >= 0 and isqrt(n)**2 == n

for I, upper in [((0,1,3,51,52,54),2), ((0,1,2,51,53,54),3)]:
    D = I[1:]
    c = prod(D)
    E = [-c//d for d in D]
    S = sorted({2} | {int(p) for u,v in combinations(E,2) for p in factorint(abs(u-v))})
    width = 1+len(S)
    def sqcl(n):
        assert n
        z = int(n<0)
        n = abs(n)
        for i,p in enumerate(S,1):
            while n%p == 0:
                n //= p
                z ^= 1<<i
        assert square(n), (n,S)
        return z
    def vec(entries):
        bits = [sqcl(n) for n in entries]
        assert reduce(int.__xor__, bits) == 0
        return sum(a<<(i*width) for i,a in enumerate(bits[:4]))
    basis = {}
    for e in E:
        insert(basis, vec([e-r if e!=r else prod(e-z for z in E if z!=e) for r in E]))
    print("I",I,"torsion-image dimension",len(basis))
    insert(basis,vec([-e for e in E]))  # t=0,y=1
    print("including (t,y)=(0,1): image dimension",len(basis),flush=True)

    # In z=(x+offset)/scale take U=A*z^2+B*z+C, z'=A*z.
    # The norm of x+d, up to a common factor, is
    # F_d=C*scale^2-B*scale*(d-offset)+A*(d-offset)^2.
    # Norms in the quintic model are F_d/F_0 times rational squares.
    primes = [11,19,23,29,31,37,41,43,47,59,61,67,71]
    qr = {p:np.isin(np.arange(p),[(j*j)%p for j in range(p)]) for p in primes}
    H = 80
    b0,c0 = (a.reshape(-1) for a in np.meshgrid(np.arange(-H,H+1,dtype=np.int64),
                                                 np.arange(-H,H+1,dtype=np.int64),indexing='ij'))
    seen = set()
    tested = found = 0
    for offset,scale in [(0,1),(54,1),(27,1),(0,3),(54,3),(27,3),(0,17),
                         (54,17),(27,9),(0,51),(54,51),(27,27),(3,7),(51,7)]:
        if len(basis) >= 4+upper:
            break
        ds = [d-offset for d in I]
        for A in range(1,H+1):
            if len(basis) >= 4+upper:
                break
            primitive = np.gcd(np.gcd(b0,c0),A)==1
            bs,cs = b0[primitive],c0[primitive]
            tested += len(bs)
            for p in primes:
                vals = np.ones(len(bs),dtype=np.int64)
                for d in ds:
                    vals = vals*((cs*scale**2-bs*scale*d+A*d*d)%p)%p
                ok = qr[p][vals]
                bs,cs = bs[ok],cs[ok]
            for B,C in zip(map(int,bs),map(int,cs)):
                delta = B*B-4*A*C
                if square(delta):
                    continue
                F = [C*scale**2-B*scale*d+A*d*d for d in ds]
                N = prod(F)
                if N<=0 or not square(N):
                    continue
                # Reduce product(scale*z'+A*(d-offset)) modulo
                # z'^2+B*z'+AC. It is A^6 times the sextic at x.
                v0,v1 = 1,0
                for d in ds:
                    v0,v1 = A*d*v0-scale*A*C*v1, scale*v0+(A*d-scale*B)*v1
                K = A**3*isqrt(N)
                assert v0*v0-B*v0*v1+A*C*v1*v1==K*K
                tr = 2*v0-B*v1
                if not ((v1 and (square(tr+2*K) or square(tr-2*K))) or
                        (not v1 and (square(v0) or square(v0*delta)))):
                    continue
                found += 1
                z = vec([f*F[0] for f in F[1:]])
                if insert(basis,z):
                    print("  independent: (offset,scale,A,B,C)",(offset,scale,A,B,C),
                          "remainder (v0,v1)",(v0,v1),"norm sqrt",K,
                          "Kummer vector",hex(z),"dimension",len(basis),flush=True)
                    if len(basis)>=4+upper:
                        break
    print("primitive quadratics screened (with chart multiplicities)",tested,
          "square remainders visited",found,"rank interval",(max(0,len(basis)-4),upper),flush=True)
```
