```python
from collections import Counter
from functools import lru_cache
from math import gcd

# Eliminate the last variable in (4.2) AFTER subtracting the common
# determinant power which makes its target exponent 1. In rank n=i-1,
# [z_i] gives ordinary one-box P branching minus (1-t) times the
# coefficient of P_{b-e_r} in (sum_j z_j^{-1})P_b. The latter is
# vertical Pieri for e_{n-1}, divided by the determinant.
def family(s):
    mu = tuple(v for v in range(2*s-1,0,-2) for _ in range(2))
    lam = (2*s,)+mu[1:-1]+(0,)
    return lam,mu

def hookmult(lam):
    return Counter((u-j,1+sum(v>=j for v in lam[r+1:]))
                   for r,u in enumerate(lam) for j in range(1,u+1))

def clean(e):
    return Counter({h:v for h,v in e.items() if v and h!=(0,1)})

def edges(mu,i):
    # i counts rows, r is zero-based. Equal bottom parts of a source
    # and target can first be dropped by determinant shift and stability.
    b = tuple(mu[j]-mu[i-1]+1+int(j==0) for j in range(i-1))
    n = len(b)
    for r,c in enumerate(b):
        if r+1<n and b[r+1]==c:
            continue
        L = lambda j: sum(v>=j for v in b[r+1:])
        psi = Counter()
        for j in range(1,c):
            l = L(j)
            psi.update(((c-j-1,l+1),(c-j+1,l)))
            psi.subtract(((c-j,l),(c-j,l+1)))
        # Independently build inverse-variable Pieri by its C minus R
        # cell factors; check the telescope for psi/pi at generic q,t.
        pi = Counter()
        for j in range(1,c+1):
            pi.update(((c-j,L(j-1)+1),(c-j+1,L(j))))
            pi.subtract(((c-j+1,L(j-1)),(c-j,L(j)+1)))
        ratio = psi.copy()
        ratio.subtract(pi)
        expected = Counter(((0,1),(c,n-r-1)))
        expected.subtract(((1,0),(c-1,n-r)))
        assert +ratio == +expected and -ratio == -expected
        # psi-(1-t)*pi = psi*(q[A]+t*q^(c-1)*t^(n-r-1)*[k])/[A+k],
        # A=k*(c-1)+n-r-1.  Leave all brackets as pairs (u,v)=[uk+v].
        l = n-r-1
        psi[c,l] -= 1
        for mon,h in [((1,0),(c-1,l)),((c-1,l+1),(1,0))]:
            if h!=(0,0):
                e = psi.copy()
                e[h] += 1
                yield r+1, mon, clean(e)

def multiple(g,h):
    a,b = g
    u,v = h
    return a*v==b*u and (gcd(a,b)%gcd(u,v)==0)

def match(e):
    den = sorted((-e).elements(),key=lambda h:-sum(h))
    if not den:
        return True
    num = list((+e).elements())
    assigned = {}
    def place(i,seen):
        for j,g in enumerate(num):
            if j in seen or not multiple(g,den[i]):
                continue
            seen.add(j)
            if j not in assigned or place(assigned[j],seen):
                assigned[j] = i
                return True
        return False
    return all(place(i,set()) for i in range(len(den)))

def at_k(e,k):
    z = Counter()
    for (a,b),v in e.items():
        z[0,a*k+b] += v
    return clean(z)

def poly_at(e,k):
    f = at_k(e,k)
    p = [1]
    for (_,h),m in f.items():
        for _ in range(m):
            p += [0]*h
            for j in range(len(p)-1,h-1,-1):
                p[j] -= p[j-h]
            a = 0
            for j,c in enumerate(p):
                a += c
                p[j] = a
            assert p.pop()==0
    for (_,h),m in f.items():
        for _ in range(-m):
            z = []
            for j in range(len(p)):
                z.append(p[j]-(p[j-1] if j else 0)+(z[j-h] if j>=h else 0))
            if len(z)<h or any(z[len(z)-h+1:]):
                return None
            p = z[:len(z)-h+1]
    return p

def run(s):
    lam,mu = family(s)
    n = len(mu)
    es = {i:list(edges(mu,i)) for i in range(2,n+1)}
    @lru_cache(None)
    def paths(i):
        if i==1:
            return 1
        return sum(paths(r) for r,_,_ in es[i])
    counts = Counter()
    first = {}
    total2 = [] if s<=5 else None
    def visit(i,mon,e,path):
        if i>1:
            for r,(a,b),f in es[i]:
                z = e.copy()
                z.update(f)
                visit(r,(mon[0]+a,mon[1]+b),z,path+[(r,(a,b))])
            return
        if match(e):
            counts["generic bracket matching"] += 1
        else:
            counts["matching failed"] += 1
            if "failure" not in first:
                first["failure"] = (path,sorted((-e).items()),sorted((+e).items()))
        if total2 is not None:
            p = poly_at(e,2)
            if p is None:
                counts["not polynomial at k=2"] += 1
            else:
                counts["negative split path at k=2"] += int(min(p)<0)
                offset = 2*mon[0]+mon[1]
                total2.extend([0]*max(0,offset+len(p)-len(total2)))
                for j,v in enumerate(p,offset):
                    total2[j] += v
    print("s",s,"split paths",paths(n),flush=True)
    visit(n,(0,0),clean(hookmult(lam)),[])
    print("counts",dict(counts),flush=True)
    if first:
        path,den,num = first["failure"]
        print("first unmatched: (destination,monomial) path",path,
              "remaining denominators",den,"numerators",num,flush=True)
    if total2 is not None and counts["not polynomial at k=2"]==0:
        audit = {3:(46,22432360729),4:(112,62907460210138830609031),
                 5:(222,58248978539380140811214591649815723331595)}
        d,v = audit[s]
        print("Pieri audit",d,total2[d],flush=True)
        assert total2[d]==v

for s in (3,4,5,6):
    run(s)
```
