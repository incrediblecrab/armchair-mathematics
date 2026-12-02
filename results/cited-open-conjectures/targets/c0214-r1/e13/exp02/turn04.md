```python
from itertools import product
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import comb, factorial
import numpy as np

def hook(la,mu,p,r):
    n = la[0]+p
    return (tuple(range(n+r,n,-1))+(n,)+la[1:],
            tuple(range(n+r-1,n-1,-1))+mu)

def monomials(values,shift):
    # Input samples at -shift,...,m-shift; output coefficients of m! Omega(t).
    m = len(values)-1
    ds = []
    while values:
        ds.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return from_differences(ds,shift)

def from_differences(ds,shift):
    m = len(ds)-1
    A = [ds[-1]]
    mult = 1
    for k in range(m-1,-1,-1):
        mult *= k+1
        z = shift-k
        A = [z*A[0]+mult*ds[k]]+[a+z*b for a,b in zip(A,A[1:])]+[A[-1]]
    return A

def direct(la,mu):
    m = sum(la)-sum(mu)
    states = []
    def visit(i,cap,bits):
        lo = mu[i] if i<len(mu) else 0
        if not lo:
            states.append(bits)
        if i<len(la):
            for v in range(max(1,lo),min(la[i],cap)+1):
                visit(i+1,v-1,bits|(1<<(v-1)))
    visit(0,la[0],0)
    ids = {x:i for i,x in enumerate(states)}
    E = {}
    for i,x in enumerate(states):
        free = ((x<<1)|1) & ~x & ((1<<la[0])-1)
        while free:
            b = free & -free
            free ^= b
            dest = (x|b) ^ (b>>1)
            if dest not in ids:
                continue
            row = (x//(b<<1)).bit_count()
            src,tgt = E.setdefault((row,row+b.bit_length()-1),([],[]))
            src.append(i)
            tgt.append(ids[dest])
    edges = [(np.array(a),np.array(b)) for _,(a,b) in sorted(E.items())]
    mark = lambda v: ids[sum(1<<(j-1) for j in v)]
    v = np.zeros(len(states),dtype=object)
    v[mark(mu)] = 1
    end = mark(la)
    ds = [0]
    for k in range(1,m+1):
        w = v.copy()
        for a,b in edges:
            w[b] += w[a]
        v = w-v
        ds.append(int(v[end]))
    return len(states),from_differences(ds,0)

@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

prefix = {}
def freepair(L,R,gap,F):
    if F<0:
        return 0
    arr = prefix.setdefault((L,R,gap),[0])
    while len(arr)<=F+1:
        z = len(arr)-1
        arr.append(arr[-1]+C(L-1+z,L-1)*(C(R+gap+z,R)+C(R+gap+z-1,R)))
    return arr[F+1]-C(L+F,L)*C(R+gap+F,R)

def pf(A):
    if not A:
        return 1
    n = len(A)
    sign = prev = 1
    for i in range(0,n-2,2):
        j = next((h for h in range(i+1,n) if A[i][h]),None)
        if j is None:
            return 0
        if j!=i+1:
            A[j],A[i+1] = A[i+1],A[j]
            for row in A:
                row[j],row[i+1] = row[i+1],row[j]
            sign = -sign
        U,V = A[i],A[i+1]
        p = U[i+1]
        for a in range(i+2,n):
            u,v,T = U[a],V[a],A[a]
            for b in range(a+1,n):
                z = (p*T[b]-u*V[b]+U[b]*v)//prev
                T[b],A[b][a] = z,-z
        prev = p
    return sign*A[-2][-1]

def omega(la,mu,t):
    # Positive-t LGV path counts; no deletion, negative flags or inferred kernels.
    s,m = len(mu),len(la)
    odd = (m-s)%2
    n,H = s+m+odd,s+1
    A = [[0]*n for _ in range(n)]
    def put(i,j,z):
        A[i][j],A[j][i] = z,-z
    for i,L in enumerate(la):
        f = i+t
        for j,u in enumerate(mu,1):
            put(j-1,s+i,C(L-u+f-j,L-u))
        for j in range(i+1,m):
            put(s+i,s+j,freepair(L,la[j],j-i,f-H))
        if odd:
            put(s+i,n-1,C(L+f-H,L))
    return (-1)**(s*(s-1)//2)*pf(A)

def fullpoly(la,mu):
    ranks = {}
    for i,L in enumerate(la):
        for j in range(i+(mu[i] if i<len(mu) else 0), i+L):
            ranks[i,j] = 1+max(ranks.get((i-1,j),0),ranks.get((i,j-1),0))
    m,h = len(ranks),max(ranks.values())
    A = monomials([0]*h+[omega(la,mu,t) for t in range(1,m-h+2)],h-1)
    den = factorial(m)
    assert sum(A)==den and A[0]==0 and A[-1]>0
    t = m-h+2
    assert sum(a*t**j for j,a in enumerate(A)) == den*omega(la,mu,t)
    return A

seed = ((13,12,11,9,8,7,5,4,3,1),(10,6,2))
for la,mu,expected in [(*seed,Fraction(69827,1115464350)),
                       (*hook(*seed,2,2),Fraction(21293,5881539300)),
                       (*hook((16,15,14,8,6,5,3,1),(9,8,7),2,2),Fraction(389,637408200))]:
    states,A = direct(la,mu)
    assert A==fullpoly(la,mu)
    ell = Fraction(A[1],factorial(len(A)-1))
    assert ell==expected
    print("Ideal-chain check:",la,mu,"ideals",states,"degree",len(A)-1,
          "linear",ell,"nonpositive nonconstant coefficients",sum(z<=0 for z in A[1:]),flush=True)

total = Counter()
for N in range(13,25):
    c = Counter()
    best = None
    for a,b,g,d in product(range(1,7),repeat=4):
        par = a,b,g,d
        if sum(par)!=N:
            continue
        la = tuple(range(N,N-a-b,-1))+tuple(range(g,0,-1))
        mu = tuple(range(a+b,b,-1))
        # Complementing the part sets and reversing the cell order preserves Omega.
        dual = (d,g,b,a)
        if dual<par:
            continue
        multiplicity = 1+(dual!=par)
        A = fullpoly(la,mu)
        m = len(A)-1
        if min(A[1:])<=0:
            print("EXCEPTION",par,la,mu,[(j,Fraction(z,factorial(m))) for j,z in enumerate(A)
                                         if j and z<=0],flush=True)
        c['representatives'] += 1
        c['parameters'] += multiplicity
        c['positive'] += multiplicity*sum(z>0 for z in A[1:])
        c['nonpositive'] += multiplicity*sum(z<=0 for z in A[1:])
        rec = (Fraction(A[1],factorial(m)),par)
        if best is None or rec<best:
            best=rec
    print("All degrees:",N,dict(c),"min linear",best,flush=True)
    total.update(c)
    prefix.clear()
print("Total:",dict(total))
```
