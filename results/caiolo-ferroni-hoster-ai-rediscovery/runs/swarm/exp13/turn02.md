```python
from math import comb
from time import monotonic
import sympy as sp

start = monotonic()
N = 100
K = 8 * (((N+2)*(1+(2*N+3).bit_length())+7)//8)
X = 1 << K
D, A, B, rows = {}, {}, {}, {}
z = sp.Symbol("z")

def row(a,b):
    if a == 0:
        rows[b] = []
        for j in range(b+1):
            m, c = b-j, comb(b,j)
            v = [c*comb(m,i) for i in range(m+1)]
            rows[b].append(([w*3**i for i,w in enumerate(v)],
                            [w*3**m for w in v]))
    else:
        def extend(p,c):
            return [c*p[0], *(c*v+w for v,w in zip(p[1:],p)), p[-1]]
        rows[b] = [(extend(j,1),extend(s,2)) for j,s in rows[b]]
    return rows[b]

def numerator(v,d):
    y = (v << ((d+1)*K)) - v
    return y if d%2 else -y

def divide(v):
    q, rem = divmod(v,X-1)
    assert rem == 0
    return q

def compute(a,b,n):
    J,S,U,V = ([0]*(n+1) for _ in range(4))
    for j,(jj,ss) in enumerate(row(a,b)):
        m = b-j
        for i,(w,s) in enumerate(zip(jj,ss)):
            d = n-i-2*j
            if d:
                J[d] += w*D[i,j]
                S[d] += s*A[i,j]
        if m:
            i = a+m
            u = comb(b,j)*3**m
            U[m] += u*B[i,j]
            V[m] += u*D[i,j]
    if n:
        D[a,b] = (-1 if n%2 else 1)*(1 << (n*K)) + divide(
            sum(numerator(J[d],d) for d in range(1,n+1)))
    else:
        D[a,b] = 1
    J[0] = V[0] = D[a,b]
    A[a,b] = (-1 if (n+1)%2 else 1)*(1 << ((n+1)*K)) + divide(
        sum(numerator(S[d],d) for d in range(1,n+1)) +
        sum(numerator(w,d+1) for d,w in enumerate(J)))
    B[a,b] = divide(sum(numerator(U[d],d) for d in range(1,n+1)) -
                    sum(numerator(w,d+1) for d,w in enumerate(V)))

def coeffs(v,n):
    buf = v.to_bytes((n+1)*(K//8),'little')
    return [int.from_bytes(buf[i:i+K//8],'little') for i in range(0,len(buf),K//8)]

def gamma(p):
    n = len(p)-1
    g = []
    for k in range(n//2+1):
        g.append(p[k]-sum(v*comb(n-2*j,k-j) for j,v in enumerate(g)))
    assert min(g)>0
    return g

# A point (m,e) denotes -m*2**e. Only integer signs are used.
def sig(g,point):
    m,e = point
    v = g[-1]
    if e >= 0:
        x = -(m << e)
        for c in g[-2::-1]:
            v = v*x+c
    else:
        k = -e
        for j,c in enumerate(g[-2::-1],1):
            v = -m*v+(c << (j*k))
    return (v>0)-(v<0)

def propose(g,n):
    d = len(g)-1
    for k in (2,4,6):
        w = 1 << k
        runs = []
        for e in range(2*n.bit_length()+3,-n-18,-1):
            for m in range(2*w-1,w-1,-1):
                pt = (m,e-k)
                s = sig(g,pt)
                if not s:
                    continue
                if not runs or runs[-1][0]!=s:
                    runs.append((s,[]))
                runs[-1][1].append(pt)
        if len(runs)==d+1:
            return [pts[len(pts)//2] for s,pts in runs[1:-1]]
    return None

def separates(g,pts):
    d = len(g)-1
    return pts is not None and all(sig(g,p)==(-1)**(d-i)
                                   for i,p in enumerate(pts,1))

# Alternating signs at the d-1 separators give a square-free Sturm chain
# g,Q,Q',...,constant, Q monic with those separators as simple zeros.
def fallback(g):
    f = sp.Poly.from_list(g[::-1],z)
    fac = f.sqf_list()[1]
    return (sum(int(m*h.count_roots(-sp.oo,0)) for h,m in fac),
            all(m==1 for h,m in fac))

total = roots = common_ranks = individual = repeated = 0
for n in range(N+1):
    gs = []
    for b in range(n//2+1):
        a = n-2*b
        compute(a,b,n)
        if a<2 or b<1 or 2*a+3*b<=14:
            continue
        p = coeffs(A[a,b]+B[a,b],n)
        assert p==p[::-1] and p[0]==2**a*3**b-2**b
        g = gamma(p)
        if (a,b)==(3,3):
            assert g==[208,118339,3513702,15770148,10064628]
        gs.append((a,b,g))
    if gs:
        pts = propose(gs[len(gs)//2][2],n)
        common = True
        for a,b,g in gs:
            d = len(g)-1
            if not separates(g,pts):
                common = False
                individual += 1
                local = propose(g,n)
                count,simple = (d,True) if separates(g,local) else fallback(g)
                repeated += not simple
                if count != d:
                    print("COUNTEREXAMPLE", a,b,"H ascending",coeffs(A[a,b]+B[a,b],n),
                          "gamma ascending",g,"negative roots counted with multiplicity",count,flush=True)
                    raise SystemExit
            total += 1
            roots += d
        common_ranks += common
        if n in (10,30,54,75,90,100):
            print("degree",n,"splits",len(gs),"common separators",common,
                  "first/last interior separators (m,e)=-m*2^e",
                  (pts[0],pts[-1]) if pts else None,flush=True)
    if n in (54,75,90,100) or monotonic()-start>235:
        print("through",n,"cases",total,"negative gamma roots",roots,
              "ranks sharing separators",common_ranks,
              "individual certificates needed",individual,"repeated",repeated,
              "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235:
        break
```
