```python
from collections import Counter

def factors(mu, nu, k):
    def cells(shape):
        return {(r,b): (w-b+k*(1+sum(s>=b for s in shape[r:])),
                        w-b+1+k*sum(s>=b for s in shape[r:]))
                for r,w in enumerate(shape, 1) for b in range(1,w+1)}
    M,N = cells(mu),cells(nu)
    strip = M.keys()-N.keys()
    rows,cols = {r for r,b in strip},{b for r,b in strip}
    F = Counter(a for a,d in M.values())
    for (r,b),(a,d) in N.items():
        F[k*r-b+1] += 1
        F[a] -= 1
        if r in rows and b not in cols:
            A,D = M[r,b]
            F.update([a,D])
            F.subtract([d,A])
    F.pop(1,None)
    return F

def diff(F,G):
    D = F.copy()
    D.subtract(G)
    return sorted((a,e) for a,e in D.items() if e)

def ratio(num,den):
    f = Counter(num)
    f.subtract(den)
    f.pop(1,None)
    return f

for k in (3,5,8,12,13,19):
    mu = k+2,k,k-1,1
    base = k,k,k-1,1
    F = factors(mu,base,k)
    trial = list(range(1,2*k+1))+[k,3*k,4*k+2,k+3]+list(range(2*k+4,3*k+2))
    print("A",k,"base discrepancy",diff(F,ratio(trial,[])))
    for i,(num,den) in enumerate((
        ([2*k-1,2*k+2,3*k],[k+1,k+3,3*k-1]),
        ([k-2,k,2*k-1,3*k+3],[k+1,2*k-2,2*k+4]),
        ([k,3*k-2,5*k+1],[2*k-2,3*k-1,4*k+2])),1):
        nu = tuple(w-(r==i) for r,w in enumerate(base))
        G = factors(mu,nu,k)
        R = G.copy()
        R.subtract(F)
        print("  row",i+1,"observed",diff(G,F),"discrepancy",diff(R,ratio(num,den)))

for h in (1,2,3,5,13):
    mu = (6,)+(3,)*h+(2,1)
    base = mu[1:]+(0,)
    F = factors(mu,base,3)
    u = 3*h+1
    E = [3*r-b+1 for r,w in enumerate(base,1) for b in range(1,w+1)]
    print("B",h,"base discrepancy",diff(F,ratio(E+[5,4,3,u+5,u+9,u+13],[])))
    for i,(num,den) in enumerate((
        ([5,9,u+11],[4,8,u+13]),
        ([3,5,u+7],[4,4,u+9]),
        ([3,7,u+3],[4,8,u+5])),1):
        nu = list(base)
        nu[-i] += 1
        R = factors(mu,nu,3)
        R.subtract(F)
        print("  added column",i,"discrepancy",diff(R,ratio(num,den)))
```
