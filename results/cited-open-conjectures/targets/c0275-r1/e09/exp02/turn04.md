```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import prod
import numpy as np
from sympy import nextprime

# Certify divisor extraction over Q(independent weights), not just at points
# of the divisors. Use the rank-four central matroid from turn 2.
pts = [(0,0,1),(1,0,1),(3,0,1),(0,1,1),(2,1,1),(7,1,1),
       (2,1,3),(21,3,10),(19,2,7)]
@lru_cache(None)
def pap(t):
    if sorted(t)==[6,7,8]:
        return (-1)**sum(x>y for i,x in enumerate(t) for y in t[i+1:])
    (x,y,z),(a,b,c),(u,v,w)=[pts[i] for i in t]
    d=x*(b*w-c*v)-y*(a*w-c*u)+z*(a*v-b*u)
    return (d>0)-(d<0)
def lift(ch,e,t):
    if len(set(t))!=len(t): return 0
    order=[t.index(e)] if e in t else sorted(range(len(t)),key=t.__getitem__)
    for i in order:
        v=(-1)**(len(t)-1-i)*ch(t[:i]+t[i+1:])
        if v: return v
    return 0
@lru_cache(None)
def N(t): return (-1)**t.count(10)*lift(pap,9,tuple(min(i,9) for i in t))
@lru_cache(None)
def M(t): return lift(N,12,t)
def mask(it): return sum(1<<i for i in it)
def sub(s):
    v=s
    while True:
        yield v
        if not v: break
        v=(v-1)&s
def coc(ch,n,r):
    out=set()
    for b in combinations(range(n),r-1):
        v=[ch(b+(i,)) for i in range(n)]
        s=mask(i for i,x in enumerate(v) if x)
        a=mask(i for i,x in enumerate(v) if x>0)
        if s: out.update(((a,s),(a^s,s)))
    return sorted(out)
def support(q,cc):
    z=0
    for a,s in cc:
        if q&s==a: z|=s
    return z

n,r=12,4
I=(1<<n)-1
g=1<<n
nc,mc=coc(N,n,r),coc(M,n+1,r+1)
bases=[mask(t) for t in combinations(range(n),r) if N(t)]
rk=[max((s&b).bit_count() for b in bases) for s in range(I+1)]
assert all((I^(s&I)).bit_count()==rk[I^(s&I)]==r for a,s in mc if a&g)
F={q for q in range(I+1) if support(q|g,mc)==I|g}
U={q for q in F if any(q&s==a for a,s in nc)}
B=sorted(F-U)
print("F,U,B",len(F),len(U),len(B))
poly=Counter()
counts=Counter()
for k in range(I):
    if any((rk[k^e]!=rk[k] if k&e else rk[k|e]==rk[k])
           for e in (1<<i for i in range(n))): continue
    j=I^k
    d=r-rk[k]
    beta=(-1)**(d-1)*sum((-1)**x.bit_count()*(r-rk[k|x]) for x in sub(j))
    s=k.bit_count()-rk[k]
    h=(-1)**s*sum((-1)**x.bit_count() for x in sub(k)
                   if x.bit_count()+rk[k^x]-rk[k]==s)
    if not beta*h or j.bit_count()==1: continue
    poly[j.bit_count()]+=beta*h
    local={q&k for q in F}
    lu={v for v in local if any(s&k and v&s&k==a&k for a,s in nc)}
    lb=local-lu
    cc=[(a,s) for a,s in nc if not k&s]
    T={t for t in sub(j) if support(t,cc)==j}
    e=j&-j
    bt={t for t in T if t&e and not any(not s&e and t&s==a for a,s in cc)}
    assert (len(bt),len(lb))==(beta,h)
    assert all(t|v in U for t in T for v in local)

    # A symbolic row H_t is the alternating sum, over nonzero faces of t,
    # of the t-row of V(z)^(-1) lifted into the fiber with fixed outside
    # signs. Multiplication by V cancels V(z) exactly. What remains is
    # b_Sep(t,q) times an INTEGER. Verify every such integer, before any
    # specialization. All H_t denominators omit the deconing variable e.
    for t in bt:
        supports={0}
        for a,supp in cc:
            if t&supp==a: supports |= {u|supp for u in supports}
        zs=[j^u for u in supports if u]
        assert all(not z&e for z in zs)
        for z in zs:
            assert all((t&(j^z))|(v&z) in T for v in T)
        for q in T:
            val=sum((-1)**(d-1-rk[k|z]+rk[k]) for z in zs if not (q^t)&z)
            assert val==(int(t==q)+(-1)**(d-1)*int((t^q)==j))
            counts["generic central row entries"]+=1

    # For q_K unbounded the local Gram projection kills the column.
    # Otherwise verify the interpolation fiber. Its V(L) inverse exists
    # since V(L)(0)=I and omits at least one variable of j. Outside L the
    # separators are constant across the fiber; inside L multiplication
    # cancels V(L) exactly, including when q_L is not a restriction tope.
    hard=0
    for q in U:
        if q&k in lu: continue
        choices=[]
        for a,supp in cc:
            if q&supp!=a: continue
            L=j^supp
            little={t&L for t in T}
            choices.append((q&L not in little,L.bit_count(),a,L))
        need,_,a,L=max(choices)
        assert L!=j and a==q&(j^L)
        little={t&L for t in T}
        assert all(a|v in T for v in little)
        hard+=need
        counts["interpolated columns"]+=1
    counts["off-tope interpolations"]+=hard
    print("K mask",k,"|J|",j.bit_count(),"beta,h",beta,h,
          "off-tope columns",hard,flush=True)

degree=2*sum((m-1)*v for m,v in poly.items())
assert degree==2*r*len(B)
print("generic certificate counts",sorted(counts.items()))
print("q-number exponents",sorted(poly.items()),"degree",degree,flush=True)

# Independent integer check from the paper's bounded common-face definition.
# Enumerate each face below a bounded tope by its feasible sign cube.
bi={b:i for i,b in enumerate(B)}
S=np.zeros((len(B),len(B)),dtype=np.int64)
faces=Counter()
for i,b in enumerate(B):
    good={0}
    for size in range(r+1):
        for t in combinations(range(n),size):
            z=mask(t)
            if (b^z) not in F or any((z^(1<<e)) not in good for e in t): continue
            good.add(z)
            faces[size]+=1
            for sep in sub(z):
                col=bi.get(b^sep)
                if col is not None:
                    S[i,col]+=(-2)**sep.bit_count()*3**(r-size)
assert np.array_equal(S,S.T)
goal=prod(((4**m-1)//3)**v for m,v in poly.items())
had2=prod(sum(int(x)**2 for x in row) for row in S)
def detmod(A,p):
    A=A.copy()%p
    det=1
    for i in range(len(A)):
        nz=np.flatnonzero(A[i:,i])
        if not len(nz): return 0
        j=i+int(nz[0])
        if j!=i:
            A[[i,j]]=A[[j,i]]
            det=-det
        v=int(A[i,i])
        det=det*v%p
        mult=A[i+1:,i]*pow(v,-1,p)%p
        A[i+1:,i+1:]=(A[i+1:,i+1:]-mult[:,None]*A[i,i+1:])%p
    return det
mod,p,npr=1,1000000000,0
while mod*mod<=4*max(had2,goal*goal):
    p=int(nextprime(p))
    assert detmod(S,p)==goal%p,("integer determinant mismatch",p)
    mod*=p
    npr+=1
print("bounded face incidences by codimension",sorted(faces.items()))
print("det S_2 equals predicted INTEGER; bits",goal.bit_length(),
      "CRT primes",npr,"modulus bits",mod.bit_length(),
      "squared Hadamard bound bits",had2.bit_length(),flush=True)
```
