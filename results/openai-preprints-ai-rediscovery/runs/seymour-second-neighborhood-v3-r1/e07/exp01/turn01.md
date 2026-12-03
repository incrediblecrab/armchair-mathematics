```python
from itertools import product, combinations
from math import gcd
import sympy as sp

# Check the rank-two calculation symbolically before testing graph matrices.
# b=B[v,u], t=B[v,L], k=B[K,u], h=B[K,L], p=x[v], q=x[K].
b,t,k,h,c,p,q = sp.symbols("b t k h c p q")
S = sp.Matrix([[1+c*b-k, h-c*t], [b, 1-t]])
D = (1-k)*(1-t) + b*(c-h)
E = (c-h)*p - (1-t)*q
T = (1-k)*p + b*q
assert sp.expand(S.det()-D) == 0
assert (S.adjugate()*sp.Matrix([c*p-q,p])-sp.Matrix([E,T])).applyfunc(sp.expand) == sp.zeros(2,1)
assert sp.expand(D*p-b*E+t*T-T) == 0
assert sp.expand(T.subs({p:b,q:k})-b) == 0
print("D =", D, "; D*x'[i] = D*x[i] - B[i,u]*E + B[i,L]*T")
print("E =", E, "; T =", T, "; D*x'[v] = T; D*B'[v,u] = b")

def neighborhoods(F):
    return [s.union(*(F[a] for a in s)) for s in F]

def signed(F):
    R = neighborhoods(F)
    return sp.Matrix(len(F),len(F),lambda i,j:
                     1 if j in F[i] else -1 if j in R[i] else 0)

def insertion(F,R,u,v):
    K = F[v]-R[u]
    L = {i for i in range(len(F)) if u in F[i] and v not in R[i]}
    if len(K)==len(L)==1:
        return (u,v,next(iter(K)),next(iter(L)),1+int(v in R[u]))

def refit(B,x,op):
    u,v,K,L,c = op
    b,t,k,h = B[v,u],B[v,L],B[K,u],B[K,L]
    D = (1-k)*(1-t)+b*(c-h)
    if not D:
        return ("singular", D, None)
    E = (c-h)*x[v]-(1-t)*x[K]
    T = (1-k)*x[v]+b*x[K]
    xp = x-B[:,u]*(E/D)+B[:,L]*(T/D)
    assert xp[v]==T/D
    return ("passes" if min(xp)>0 else "fails D>0" if D>0 else "fails D<0",D,xp)

# Relax exactly ONE actual second-neighbor coefficient from -1 to 0.
# Keep the omitted position identical for the two refits and outside the
# endpoint rows and columns. These are tests of the algebra, not graphs
# witnessing not-P. Search for simultaneous failure in this narrow relaxation.
examples = {}
for n in range(4,12):
    for choices in product((-1,0,1), repeat=(n-1)//2):
        A = {s*i % n for i,s in enumerate(choices,1) if s}
        if not A or gcd(n,*A)!=1:
            continue
        F = [{(a+i)%n for a in A} for i in range(n)]
        R = neighborhoods(F)
        if len(R[0])!=2*len(A):
            continue
        pairs = []
        for u,v in combinations(range(1,n),2):
            if v in F[u] or u in F[v]:
                continue
            f,g = insertion(F,R,u,v), insertion(F,R,v,u)
            if f and g:
                pairs.append((f,g))
        if not pairs:
            continue
        M0 = signed(F)
        for j in sorted(R[0]-F[0]):
            M = M0.copy()
            M[0,j] = 0
            try:
                B = M.inv(method="DM")
            except sp.matrices.exceptions.NonInvertibleMatrixError:
                continue
            if min(B)<0:
                continue
            x = B*sp.ones(n,1)
            for f,g in pairs:
                if j in f[:2]:
                    continue
                af,ag = refit(B,x,f),refit(B,x,g)
                if "passes" in (af[0],ag[0]):
                    continue
                away = 0 not in (f[3],g[3]) and j not in (f[2],g[2])
                key = (tuple(sorted((af[0],ag[0]))),away)
                if key in examples:
                    continue
                data = []
                for op,(status,D,xp) in ((f,af),(g,ag)):
                    u,v,K,L,c = op
                    G = [s.copy() for s in F]
                    G[u].add(v)
                    N = signed(G)
                    assert N[0,j]==-1
                    N[0,j]=0
                    diff = sp.zeros(n)
                    diff[u,v],diff[u,K],diff[L,v]=c,-1,-1
                    assert N==M+diff and N.det()==D*M.det()
                    if D:
                        assert N*xp==sp.ones(n,1) and D*N.inv()[v,u]==B[v,u]
                    data.append((op,D,None if xp is None else list(xp)))
                examples[key] = (n,sorted(A),(0,j),data)
for key,value in examples.items():
    print("relaxed example:",key,value)
```
