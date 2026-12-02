```python
from functools import cache
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from math import comb, prod
from sympy import ZZ
from sympy.polys.rings import ring

R,x = ring("x", ZZ)
O,U = R.zero,R.one

def mul(A,B,q):
    return tuple(sum((A[i]*B[d-i] for i in range(d+1) if A[i] and B[d-i]), O)
                 for d in range(q+1))

@cache
def P(n):
    A = (x if n else U,O,O,O)
    for h in range(1,n):
        A = tuple((x+h)*A[d]+((n-h)*A[d-1] if d else O) for d in range(4))
    return A

@cache
def direct(J):
    if not J: return (U,O,O,O)
    i = len(J)-1
    A = [O]*4
    for v,j in enumerate(J):
        T = mul(P(i+j),direct(J[:v]+J[v+1:]),3)
        for d in range(4): A[d] += (-1)**(v+i)*T[d]
    return tuple(A)

# In the v=log(du/dt) coordinate use q=v_u-1 and
# d_t^j exp(xu)=exp(xu+jv)*sum_k f(j,k) q^k.
@cache
def f(j,k):
    if j == 0: return (U if k==0 else O,O,O,O)
    if k<0 or k>j: return (O,)*4
    A,B = f(j-1,k), f(j-1,k-1)
    return tuple((x+j-1+k)*A[d]+(j+k-2)*B[d]-(k*A[d-1] if d else O)
                 for d in range(4))

def shifts(r,s):
    for pos in combinations_with_replacement(range(r),s):
        m=[0]*r
        for i in pos: m[i]+=1
        yield tuple(m)

def delta(E):
    return prod(b-a for a,b in combinations(E,2))

def calc(J):
    r=len(J)
    D=comb(r,2)
    bins=[defaultdict(lambda: O) for _ in range(4)]
    total=[O]*4
    for s in range(4):
        h=3-s
        for m in shifts(r,s):
            E=tuple(j+k for j,k in zip(J,m))
            C=(U,)+(O,)*h
            for j,k in zip(J,m): C=mul(C,f(j,k),h)
            V=[comb(D,i) for i in range(h+1)]
            for a,b in combinations(range(r),2):
                V=[v*(E[b]-E[a])+((m[a]-m[b])*V[i-1] if i else 0)
                   for i,v in enumerate(V)]
            T=mul(C,tuple(z*U for z in V),h)
            for i,t in enumerate(T): total[s+i]+=t
            bins[s][tuple(sorted(E))]+=T[-1]
            if s==1:
                # q(v)=b exp((1-b)v)*(1+b^2*(exp(v)-1)) mod b^4.
                extra=C[0]*(delta(tuple(j+2*k for j,k in zip(J,m)))-delta(E))
                total[3]+=extra
                bins[s][tuple(sorted(E))]+=extra
    return tuple(total),bins

# Check the all-rank mechanism for shift three independently of the extraction.
# For the geometric expansion in the hypothesis, H[j,n]=F(j,n-j)|_{c=1}
# is the output from e_0 of B[n,l]=(x+n) 1{l>n}.
# For the normalized expansion above use the two-step kernel
# B[n,n+1]=x+n, B[n,n+2]=n. Both kernels are coefficientwise TP.
@cache
def geometric(j,n):
    if j==0: return U if n==0 else O
    if n<j: return O
    return sum(((x+h)*geometric(j-1,h) for h in range(j-1,n)),O)

@cache
def normalized(j,n):
    if j==0: return U if n==0 else O
    if n<j: return O
    return (x+n-1)*normalized(j-1,n-1)+(n-2)*normalized(j-1,n-2)

def top_groups(J,H):
    r=len(J)
    A=defaultdict(lambda: O)
    for m in shifts(r,3):
        E=tuple(a+b for a,b in zip(J,m))
        d=delta(E)
        if d:
            A[tuple(sorted(E))]+=d*prod((H(j,n) for j,n in zip(J,E)),start=U)
    return A

def sign(p):
    return "-" if any(c<0 for c in p.values()) else "+" if p else "0"

tests=[J for r in range(1,5) for J in combinations(range(8),r)]
tests.extend([(1,2,3,4,5),(2,3,5,8,9),(0,1,3,6,7,9),(3,4,5,6,7,8),
              (1,2,3,5,8,10,11),(0,1,3,6,7,9,12,13)])
byrank=Counter()
prefix=Counter()
examples={}
for J in tests:
    A,B=calc(J)
    assert direct(J)==A,J
    assert all(c>=0 for c in A[3].values()),("direct negative",J,A[3])
    G=top_groups(J,geometric)
    N=top_groups(J,normalized)
    assert all(sign(p)!="-" for p in (*G.values(),*N.values())),J
    assert all(B[3].get(E,O)==N.get(E,O) for E in B[3].keys()|N.keys())
    byrank[len(J)]+=1
    parts=[sum(z.values(),O) for z in B]
    for s in range(4):
        p=sum(parts[:s+1],O)
        prefix[len(J),s,sign(p)]+=1
        if sign(p)=="-" and (len(J),s) not in examples:
            examples[len(J),s]=(J, min((e[0],int(c)) for e,c in p.items() if c<0))
    if J in ((1,2,3),(1,2,4,7),(0,1,3,6,7,9,12,13)):
        print("J",J,"normalized cubic contributions at x=1 by total shift",
              [p(1) for p in parts],"direct sum",A[3](1))
        if J==(1,2,3): print("normalized contributions in x:",parts)
print("independently checked minors by rank:",sorted(byrank.items()))
print("signs of partial sums for shifts <=2 (rank, sign):",
      [(r,s,n) for (r,k,s),n in sorted(prefix.items()) if k==2])
print("first negative lower-shift subtotals (rank, (J,(x-degree,value))):",
      [(r,v) for (r,k),v in sorted(examples.items()) if k==2])
```
