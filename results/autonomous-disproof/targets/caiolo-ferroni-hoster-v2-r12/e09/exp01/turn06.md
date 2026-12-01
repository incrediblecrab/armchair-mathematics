```python
from functools import cache
from math import comb

# Independent certificate from C H* = Z(-x), without using the flag h-vector.
# For a proper flag T, the last factor is (-x)^g-C_g. Its flag weight in H*
# is (-1)^(r+|T|+1) times U_(g-1) times U_gap for each preceding gap,
# where U_i=1+x+...+x^i. U_i has gamma coefficients (-1)^k binom(i-k,k).
S, DEN, LIMIT = 32, 108, 192

def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c

@cache
def flags(r):
    U = [[(-1)**k*comb(i-k,k) for k in range(i//2+1)] for i in range(r+1)]
    out = []
    for mask in range(1 << (r-1)):
        T = [i for i in range(1,r) if mask & (1 << (i-1))]
        prev = 0
        g = [(-1)**(r+len(T)+1)]
        for t in T:
            g = mul(g,U[t-prev])
            prev = t
        g = mul(g,U[r-1-prev])
        out.append((T[0] if T else 0,prev,
                    (mask ^ (1 << (prev-1))) if T else 0,g))
    return out

def rows_at(r,q):
    d = (r-1)//2
    P = [q**i for i in range(r+1)]
    B = [[1]]
    for j in range(1,r):
        b = B[-1]
        B.append([1]+[b[t-1]+P[t]*b[t] for t in range(1,j)]+[1])
    K = [[[0]*(d+1) for j in range(r)] for t in range(r)]
    inner = [1]*(1 << (r-1))
    for mask,(t,j,prev,g) in enumerate(flags(r)):
        inner[mask] = B[j][prev.bit_length()]*inner[prev]
        for k,v in enumerate(g):
            K[t][j][k] += v*inner[mask]
    suf = [1]*r
    for j in range(r-2,-1,-1):
        suf[j] = suf[j+1]*(P[j+1]-1)
    scale = [(S*q)**k for k in range(d+1)]
    for w in range(1,r+2):
        N = P[r]*w
        A = [[0]*(d+1) for _ in range(r)]
        A[0] = [v*suf[0] for v in K[0][0]]
        pref = 1
        for j in range(1,r):
            if j>1:
                pref *= P[r-j+1]*w-1
            base = pref*suf[j]
            for t in range(1,j+1):
                row = A[int(t==1)]
                for k,v in enumerate(K[t][j]):
                    row[k] += v*(N-1)*base
                    if t>=2:
                        A[t][k] -= v*(q-1)*(P[r-t]*w-1)*base
        yield [a*s for row in A for a,s in zip(row,scale)]

def diff(rows):
    out = []
    while rows:
        out.append(rows[0])
        rows = [[b-a for a,b in zip(u,v)] for u,v in zip(rows,rows[1:])]
    return out

def newton(r):
    d = (r-1)//2
    degree = r*(r-1)+d
    temp = [[] for _ in range(r)]
    for q in range(r+1,r+degree+3):
        cols = diff(list(rows_at(r,q)))
        assert not any(cols.pop())
        for data,col in zip(temp,cols):
            data.append(col)
    tab = []
    for z,col in enumerate(temp):
        data = diff(col)
        assert not any(data.pop())
        for j,row in enumerate(data):
            if any(row):
                tab.append((z==0 and j==0,
                            [row[i:i+d+1] for i in range(0,len(row),d+1)]))
    return tab

def horner(p,x):
    v = 0
    for c in p:
        v = x*v+c
    return v

def windows(tab):
    W = []
    for a in range(LIMIT+1):
        pair = [[27,108],[27,108]]
        for strict,cols in tab:
            if all(l>u for l,u in pair):
                break
            b,v,*ds = [horner(col,-a) for col in cols]
            for i,s in enumerate((1,-1)):
                l,u = pair[i]
                if l>u:
                    continue
                slope = s*v
                rhs = int(strict)-DEN*(s*b+sum(min(0,s*z) for z in ds))
                if slope>0:
                    l = max(l,-((-rhs)//slope))
                elif slope<0:
                    u = min(u,rhs//slope)
                elif rhs>0:
                    l,u = 1,0
                pair[i] = [l,u]
        W.append(pair)
    return W

def compact(W,lo,hi,parity):
    # For p in [l/108,(l+1)/108], seek a=A+floor(27*b/l).
    # If constant or reciprocal cuts fail, return piecewise constants.
    sets = {l:{a for a in range(lo,hi+1)
               if W[a][parity][0]<=l and W[a][parity][1]>=l+1}
            for l in range(27,108)}
    assert all(sets.values())
    for b in sorted(range(-128,129),key=abs):
        ok = set.intersection(*[{a-(27*b//l) for a in good} for l,good in sets.items()])
        if ok:
            A = min(ok)
            return ("A,b",A,b), {l:A+27*b//l for l in sets}
    pieces,selected = [],{}
    l = 27
    while l<108:
        u,a = max((W[a][parity][1],a) for a in sets[l])
        pieces.append((l,u,a))
        selected.update((j,a) for j in range(l,u))
        l = u
    return ("pieces",pieces),selected

bands = {7:[(1,65),(66,192)],9:[(1,35),(36,80),(81,192)],
         11:[(1,21),(22,61),(62,101),(102,192)]}
for r in (7,9,11):
    tab = newton(r)
    W = windows(tab)
    cuts = [{l:0 for l in range(27,108)}]
    assert W[0][0]==[27,108]
    for j,(lo,hi) in enumerate(bands[r],1):
        model,selected = compact(W,lo,hi,j%2)
        cuts.append(selected)
        print("r",r,"cut",j,"model",model,flush=True)
    # Verify the selected cuts again with endpoint minima, without the
    # window-solving divisions. Count zeros and negative Newton bounds.
    tested = zero = negative = 0
    smallest_constant = None
    for j,selected in enumerate(cuts):
        s = (-1)**j
        grouped = {}
        for l,a in selected.items():
            grouped.setdefault(a,[]).append(l)
        for a,L in grouped.items():
            low,high = min(L),max(L)+1
            for strict,cols in tab:
                b,v,*ds = [s*horner(col,-a) for col in cols]
                bound = DEN*(b+sum(min(0,z) for z in ds))+min(low*v,high*v)
                tested += 1
                zero += bound==0
                negative += bound<0
                if strict:
                    smallest_constant = bound if smallest_constant is None else min(smallest_constant,bound)
    assert negative==0 and smallest_constant>0
    print("r",r,"nontrivial Newton rows",len(tab),"coefficient bounds",tested,
          "negative",negative,"zero",zero,"minimum constant lower bound",
          smallest_constant,flush=True)
```
