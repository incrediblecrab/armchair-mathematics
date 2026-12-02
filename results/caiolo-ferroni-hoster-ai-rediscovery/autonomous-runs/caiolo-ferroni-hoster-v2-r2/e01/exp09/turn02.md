```python
from functools import cache
from itertools import accumulate
from math import comb, prod
from fractions import Fraction

types = [(k,a,r-k-a) for r in range(6)
         for k in range(min(r,2)+1) for a in range(r-k+1)]

@cache
def T(q,i):
    return prod(q**i-q**j for j in range(i))

@cache
def G(q,d,i):
    return prod(q**d-q**j for j in range(i))//T(q,i) if 0 <= i <= d else 0

def count(q,v,u):
    k,a,b = v
    h,i,j = u
    if h>k or i>a or j>b:
        return 0
    return G(q,k,h)*G(q,a,i)*G(q,b,j)*q**((k-h)*(i+j))

def direct(q,m,n):
    # Compress each incidence function into a matrix with upper flat as row,
    # summing over lower flats of the specified column type. Products reverse.
    V = types+[(2,m,n)]
    R = list(map(sum,types))+[6]
    Z = [[count(q,v,u) for u in V] for v in V]
    N = len(V)
    M = [[0]*N for _ in V]
    for t in range(N):
        M[t][t] = 1
        for s in range(t):
            M[t][s] = -sum(Z[t][w]*M[w][s] for w in range(s,t))
    H = [[1]]
    for t in range(1,N):
        p = [0]*R[t]
        for s in range(t):
            if not Z[t][s]:
                continue
            d = R[t]-R[s]
            c = [0]*(d+1)
            for w in range(s,t+1):
                c[R[w]-R[s]] += (-1)**d * Z[t][w]*M[w][s]
            assert sum(c)==0
            for j,b in enumerate(accumulate(c[:-1])):
                for i,h in enumerate(H[s]):
                    p[i+j] -= b*h
        H.append(p)
    p = H[-1]
    assert p==p[::-1]
    a,b = p[0],p[1]-5*p[0]
    return p,(a,b,p[2]-10*a-3*b)

# Independently get the three gamma coefficients by flag enumeration, Thm 4.9.
B = [[0]*3 for _ in range(32)]
for omitted in range(16):
    if omitted & (omitted<<1):
        continue
    S = 31 ^ omitted
    for U in range(32):
        if U & S == U:
            B[U][omitted.bit_count()] += (-1)**((S^U).bit_count())

def flagweights(q):
    chains = {}
    weights = {}
    for v in types:
        r = sum(v)
        k,a,b = v
        F = {0:1} if r==0 else {}
        for u,Fu in chains.items():
            z = count(q,v,u)
            if not z:
                continue
            bit = 1<<(r-1)
            for mask,h in Fu.items():
                F[mask|bit] = F.get(mask|bit,0)+z*h
        chains[v] = F
        w = weights.setdefault((a,b),[0]*3)
        f = G(q,2,k)*q**((2-k)*(a+b))
        for e in range(3):
            w[e] += f*sum(c*B[s][e] for s,c in F.items())
    return weights

for q,m,n in [(2,5,5),(2,5,9),(3,6,8)]:
    p,g = direct(q,m,n)
    w = flagweights(q)
    assert g == tuple(sum(z[e]*G(q,m,a)*G(q,n,b)
                          for (a,b),z in w.items()) for e in range(3))
    print("direct incidence inverse: (q,m,n), H ascending, gamma:",
          (q,m,n),p,g)

def coefficients(q):
    L = T(q,5)
    fac = [[1]]
    for j in range(5):
        h = fac[-1]
        fac.append([a*(q**5-q**j)+b for a,b in zip(h+[0],[0]+h)])
    # g is L*gamma in the variables X-q^5 and Y-q^5.
    g = [{} for _ in range(3)]
    for (a,b),w in flagweights(q).items():
        s,r = divmod(L,T(q,a)*T(q,b))
        assert not r
        for i,c in enumerate(fac[a]):
            for j,d in enumerate(fac[b]):
                for e in range(3):
                    g[e][i,j] = g[e].get((i,j),0)+s*c*d*w[e]
    # Return coefficients of L^2*g1^2 and L^2*4*g0*g2 at Y=X+v.
    ans = []
    for a,b,f in ((1,1,1),(0,2,4)):
        z,out = {},{}
        for (i,j),c in g[a].items():
            for (h,k),d in g[b].items():
                key = (i+h,j+k)
                z[key] = z.get(key,0)+f*c*d
        for (i,j),c in z.items():
            for k in range(j+1):
                key = i+j-k,k
                out[key] = out.get(key,0)+comb(j,k)*c
        ans.append(out)
    return ans

vals = [coefficients(q) for q in range(2,145)]
best = None
negative = nonzero = 0
maxdeg = -1
for key in sorted(vals[0][0]):
    A = [v[0][key] for v in vals]
    P = [v[1][key] for v in vals]
    for j in range(143):
        d = A[0]-P[0]
        if d:
            nonzero += 1
            maxdeg = max(maxdeg,j)
        negative += d<0
        if A[0]>0 and (best is None or d*best[1]<best[0]*A[0]):
            best = d,A[0],key,j
        A = [y-x for x,y in zip(A,A[1:])]
        P = [y-x for x,y in zip(P,P[1:])]
        if not any(A) and not any(P):
            break
print("independent flag certificate: nonzero, negative, max q-degree:",
      nonzero,negative,maxdeg)
print("minimum Newton coefficient ratio (D / g1^2), location:",
      Fraction(*best[:2]),best[2:])
for a,b in [(1,4),(1,5),(1,6),(1,10)]:
    print("coefficientwise certificate D >= (%d/%d) g1^2:"%(a,b),
          negative==0 and b*best[0]>=a*best[1])
```
