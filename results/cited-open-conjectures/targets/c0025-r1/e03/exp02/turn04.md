```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations
from math import factorial, gcd, lcm, prod
import numpy as np

# Model C_Th(z) as an extension of E=2_+^(1+8) by A9.
# Test both central extension signs, and keep the two split 9-cycle
# classes separate. Count involutions commuting with odd lifts in
# the whole stabilizer, not just in E.
def parts(n, lo=1):
    if not n:
        yield ()
    for k in range(lo,n+1):
        for r in parts(n-k,k):
            yield (k,)+r

def par(x):
    return x.bit_count() & 1

U=[x for x in range(512) if not par(x)]
pairs=[]
while len(U)>1:
    a=next(x for x in U if x and x.bit_count()%4==0)
    b=next(x for x in U if x.bit_count()%4==0 and par(a&x))
    pairs.append((a,b))
    U=[x for x in U if not par(x&a) and not par(x&b)]
assert len(pairs)==4

def cliff(x,s):
    t=0
    for i in range(16):
        if (s>>i)&1:
            for j,(a,b) in enumerate(pairs):
                if par(x & (a if (i>>j)&1 else b)):
                    t ^= 1<<(i^(1<<j))
    return t

def lin(cols):
    A=[0]
    for v in cols:
        A += [x^v for x in A]
    return A

rev=[int(f"{x:08b}"[::-1],2) for x in range(256)]
def c(v,w):
    return par(rev[v&240]&w)
def mul(v,w):
    return v ^ w ^ (c(v,w)<<8)
def eorder(v):
    return 4 if c(v,v) else (2 if v else 1)

def module(lam,swap,natural):
    perm=list(range(9))
    if swap:
        perm[0],perm[1]=1,0
    words=[]
    k=0
    for n in lam:
        words += [(1<<perm[k])|(1<<perm[k+j]) for j in range(1,n)]
        k+=n
    if natural:
        cols=[]
        for x in [a for a,b in pairs]+[b for a,b in reversed(pairs)]:
            for v in words:
                if par(x&v):
                    x^=v
            cols.append(sum(par(x&b)<<i | par(x&a)<<(7-i)
                            for i,(a,b) in enumerate(pairs)))
    else:
        basis=[i for i in range(16) if not par(i)]
        cols=[]
        for i in basis:
            s=1<<i
            for v in words:
                s=cliff(v,s)
            cols.append(sum(((s>>j)&1)<<k for k,j in enumerate(basis)))
    return lin(cols)

def mat(v):
    a,b=v&15,rev[v&240]
    M=np.zeros((16,16),dtype=np.int64)
    for i in range(16):
        M[a^i,i]=1-2*(par(b&i)^(v>>8))
    return M

def reference_lift(M,m):
    # Intertwine the 16-dimensional real Pauli representation with its
    # transform. Its unit orthogonal normalization only needs sqrt(2);
    # reducing modulo 257 distinguishes all signed Pauli matrices.
    assert all(c(v,v)==c(M[v],M[v]) for v in range(256))
    A=[0]
    for i in range(8):
        A += [mul(x,M[1<<i]) for x in A]
    A += [x^256 for x in A]
    I=np.eye(16,dtype=np.int64)
    P=I
    for i in range(4,8):
        P=(I+mat(A[1<<i]))@P
    b=next(P[:,j] for j in range(16) if P[:,j].any())
    b=b//int(np.gcd.reduce(np.abs(b)))
    norm=int(b@b)
    root=next(r for r in range(1,257) if r*r%257==norm%257)
    T=np.column_stack([mat(A[v])@b for v in range(16)])*pow(root,-1,257)%257
    assert np.array_equal(T.T@T%257,I)
    for i in range(8):
        assert np.array_equal(T@mat(1<<i)%257, mat(A[1<<i])@T%257)
    P=I
    for _ in range(m):
        P=P@T%257
    hpower=next(v for v in range(512) if np.array_equal(mat(v)%257,P))
    return A,hpower

def eval_model(natural):
    even=[Q(0),Q(0)]
    odd=[Counter(),Counter()]
    pairs2=[Counter(),Counter()]
    for lam in parts(9):
        if (9-len(lam))%2:
            continue
        m=lcm(*lam)
        split=int(all(k%2 for k in lam) and len(lam)==len(set(lam)))
        w=Q(2,prod(k**v*factorial(v) for k,v in Counter(lam).items())*(1+split))
        schur=(sum(k//2 for k in lam if (m//k)%2)//2)%2 if not m%2 else 0
        for swap in range(1+split):
            M=module(lam,swap,natural)
            A,hpower=reference_lift(M,m)
            hist=[Counter(),Counter()]
            for e in range(512):
                v=e
                p=0
                for _ in range(m):
                    p=mul(p,v)
                    v=A[v]
                p=mul(p,hpower)
                for j in range(2):
                    y=p^((j*schur)<<8)
                    hist[j][m*eorder(y)]+=1
                    if y==256 or c(y,y):
                        even[j]+=w/512
            key=(lam,swap)
            for j in range(2):
                if m%2:
                    odd[j][key]+=w*hist[j][m]/512
                    pairs2[j][key]+=w*hist[j][2*m]/512
                elif m%4==2:
                    h=m//2+1
                    typ=tuple(sorted(k//gcd(k,h) for k in lam for _ in range(gcd(k,h))))
                    pairs2[j][typ,0]+=w*hist[j][m]/512
    for j in range(2):
        upper=Q(0)
        print("MODULE", "deleted" if natural else "half-spin", "twist",j)
        for key,w in sorted(odd[j].items()):
            f=pairs2[j][key]/w
            assert f.denominator==1 and f.numerator%2
            upper+=w/f
            print("  odd projection",key,"stabilizer mass",w,"commuting involutions in stabilizer",f)
        lb=1-even[j]-upper
        print("even mass in Th",even[j],"odd fixer upper",upper,
              "delta lower",lb,"excess",lb-Q(89,325),
              "Frobenius denominator divides |Th|_2:",32768%even[j].denominator==0)
for natural in (False,True):
    eval_model(natural)
```
