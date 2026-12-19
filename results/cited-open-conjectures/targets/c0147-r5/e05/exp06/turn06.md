```python
from collections import Counter
from functools import cache
from itertools import permutations, product, combinations
import sympy as sp

q = sp.symbols("q")

def seed(mu, lam):
    n = sum(mu)
    cells = [(w-j, sum(y >= j for y in mu[i+1:]))
             for i,w in enumerate(mu) for j in range(1,w+1)]
    D = sum(a+2*l+1 for a,l in cells)
    L = D//2
    one = (1,) + (0,)*L

    def apply(f, ex):
        g = list(f)
        for e,v in ex.items():
            assert e > 0
            for _ in range(max(v,0)):
                for d in range(L,e-1,-1): g[d] -= g[d-e]
            for _ in range(max(-v,0)):
                for d in range(e,L+1): g[d] += g[d-e]
        return g

    def fits(rho, w):
        if len(rho)>len(w): return False
        return all(sum(rho[:i])>=sum(w[:i]) for i in range(1,len(w)))

    @cache
    def coeff(rho,w):
        if rho==w: return one
        if not fits(rho,w): return (0,)*(L+1)
        h = len(rho)
        g = [0]*(L+1)
        for nu in product(*(range(v if i+1==h else v-rho[i+1],-1,-1)
                            for i,v in enumerate(rho))):
            if sum(nu)!=w[-1]: continue
            tau=tuple(v-x for v,x in zip(rho,nu))
            shape=tuple(filter(None,tau))
            if not fits(shape,w[:-1]): continue
            changed={j for i,v in enumerate(rho) for j in range(tau[i]+1,v+1)}
            ex=Counter()
            for i,x in enumerate(nu):
                if not x: continue
                for j in range(1,tau[i]+1):
                    if j in changed: continue
                    for a,sign in [(tau,1),(rho,-1)]:
                        e=a[i]-j+2*sum(v>=j for v in a[i+1:])
                        ex[e+2]+=sign
                        ex[e+1]-=sign
            t=apply(coeff(shape,w[:-1]),ex)
            for d,c in enumerate(t): g[d]+=c
        return tuple(g)

    delta=tuple(reversed(range(len(lam))))
    signs=Counter()
    for sigma in permutations(delta):
        w=tuple(x+i-j for x,i,j in zip(lam,delta,sigma))
        if min(w)>=0:
            s=sum(sigma[i]<sigma[j] for j in range(len(sigma)) for i in range(j))
            signs[tuple(sorted(filter(None,w),reverse=True))]+=(-1)**s
    g=[0]*(L+1)
    for w,s in signs.items():
        if s:
            for d,c in enumerate(coeff(mu,w)): g[d]+=s*c
    cell=Counter(a+2*l+2 for a,l in cells)
    cell[1]-=n
    g=apply(g,cell)
    full=g+[g[D-i] for i in range(L+1,D+1)]
    v=next(i for i,c in enumerate(full) if c)
    F=sp.Poly.from_list(full[v:D-v+1][::-1],q,domain=sp.ZZ)
    # Find a compact exact certificate using only omitted brackets from c or c'.
    best=None
    for which in [1,2]:
        A=sorted(a+2*l+which for a,l in cells if a+2*l+which>1)
        divisors={a:tuple(d for d in range(2,a+1) if a%d==0) for a in set(A)}
        demand=Counter(d for a in A for d in divisors[a])
        deficit=Counter()
        for d,k in demand.items():
            p=sp.Poly(sp.cyclotomic_poly(d,q),q,domain=sp.ZZ)
            t=F
            for i in range(k):
                t,r=t.div(p)
                if not r.is_zero:
                    deficit[d]=k-i
                    break
        for size in range(len(A)+1):
            found=False
            for om in sorted(set(combinations(A,size)),key=sum):
                if not Counter(d for a in om for d in divisors[a])>=deficit: continue
                keep=Counter(A)-Counter(om)
                t=F
                for a,k in keep.items():
                    p=sp.Poly.from_list([1]*a,q,domain=sp.ZZ)
                    t=t.exquo(p**k)
                row=list(map(int,reversed(t.all_coeffs())))
                if min(row)<0: continue
                assert row==row[::-1]
                key=(len(row),size)
                if best is None or key<best[0]: best=(key,which,om,row)
                found=True
                break
            if found: break
    _,which,om,row=best
    print("mu",mu,"lambda",lam,"valuation",v,"cell exponent = arm+2leg+",which,
          "omit",om,"residual degree",len(row)-1,
          "residual ascending coefficients through midpoint",row[:(len(row)+1)//2],flush=True)

for mu,lam in [((7,6,3,2),(4,4,3,3,3,1)),((7,6,5,2),(5,5,4,4,2)),
               ((8,6,4,3),(5,4,3,3,3,3))]:
    seed(mu,lam)
```
