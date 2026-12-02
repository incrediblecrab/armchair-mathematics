```python
from math import comb
from itertools import accumulate
from sympy import Poly, symbols, oo

# Push the rank rather than the field-size bound. P and Q below are the
# actual endpoint gamma polynomials k=2 and k=q+1, not extrapolated values.
# An alternating common sign at m+1 rational points certifies the whole pencil.
def endpoint_rows(q,R):
    ga = [[1]]
    for n in range(1,R+1):
        a = ga[-1]
        ga.append([1]+[a[i-1]+q**i*a[i] for i in range(1,n)]+[1])
    qp = [q**i for i in range(2*R+1)]
    # PG; projection rank 1 without kernel; retained k=2;
    # removed k=2; removed k=q+1. Retained k=q+1 is PG.
    F = [[[1]] for _ in range(5)]
    for d in range(1,R+1):
        gam = []
        for state in range(5):
            if d==1 and state>=2:
                F[state].append(None)
                gam.append(None)
                continue
            fd, correction = [0]*(d+2), [0]*(d+1)
            for e in range(d):
                gap = d-e
                if e==0:
                    w = [1]
                elif state==0:
                    n = ga[d][e]
                    w = [n*t for t in F[0][e]]
                elif state==1:
                    n = ga[d-1][e-1]*qp[gap]
                    w = [n*t for t in F[1][e]]
                else:
                    n = ga[d-2][e-1]*qp[gap-1]
                    n *= q+1 if state==4 else 2
                    if state==2 and e<=d-2:
                        n += ga[d-2][e]
                    w = [n*t for t in F[0 if state==2 else 1][e]]
                    if e>=2:
                        u = ga[d-2][e-2]*qp[2*gap]
                        w = [a+u*b for a,b in zip(w,F[state][e])]
                if gap%2==0:
                    w = [-a for a in w]
                for i,t in enumerate(w):
                    fd[i] += t
                    fd[i+gap+1] -= t
                    correction[i+gap] -= t
            f = list(accumulate(fd[:-1]))
            F[state].append(f)
            if state!=1 and d>=6:
                h = [a+b for a,b in zip(f,correction)]
                assert h[-1]==0 and h[:-1]==h[-2::-1]
                g = []
                for i in range((d-1)//2+1):
                    g.append(h[i]-sum(g[t]*comb(d-1-2*t,i-t) for t in range(i)))
                assert min(g)>0
                gam.append(g)
            else:
                gam.append(None)
        if d>=6:
            yield d, ((gam[3],gam[4]),(gam[2],gam[0]))

BITS = 34
S = 1<<BITS

# t in (0,1) represents z=-qt/(1-t). The resulting polynomial in t
# is computed exactly, including its values at both boundary points.
def compact(g,q):
    m = len(g)-1
    w = [v*q**i for i,v in enumerate(g)]
    return [(-1)**i*sum(w[j]*comb(m-j,i-j) for j in range(i+1))
            for i in range(m+1)]

def scaled(a):
    return [c<<(BITS*j) for j,c in enumerate(reversed(a))]

def ev(rev,x):
    val = 0
    for v in rev:
        val = val*x+v
    return val

def proxy_roots(a,seed=None):
    n = len(a)-1
    if not n:
        return []
    rev = scaled(a)
    for attempt in range(2):
        if attempt:
            seed = proxy_roots([i*a[i] for i in range(1,n+1)])
        if seed is None or len(seed)!=n-1:
            continue
        mesh = [0]+seed+[S]
        vals = [ev(rev,x) for x in mesh]
        if all(x*y<0 for x,y in zip(vals,vals[1:])):
            ans = []
            for lo,hi,v in zip(mesh,mesh[1:],vals):
                while hi-lo>1:
                    mid = (lo+hi)//2
                    t = ev(rev,mid)
                    if not t:
                        lo = hi = mid
                    elif (t>0)==(v>0):
                        lo = mid
                    else:
                        hi = mid
                ans.append((lo+hi)//2)
            return ans
    raise ArithmeticError("proxy brackets not separated")

def locate(a,seed):
    # Truncation only proposes separators; no result relies on its accuracy.
    h = max(0,max(abs(c).bit_length() for c in a)-512-3*len(a))
    return proxy_roots([c>>h for c in a],seed)

def certify(pair,q,seeds):
    ps = [compact(g,q) for g in pair]
    roots = [locate(p,s) for p,s in zip(ps,seeds)]
    m = len(roots[0])
    nodes = [0]
    for i in range(m-1):
        lo = max(u[i] for u in roots)
        hi = min(u[i+1] for u in roots)
        if hi-lo<2:
            raise ArithmeticError("no common gap on proxy grid")
        nodes.append((lo+hi)//2)
    nodes.append(S)
    for p in ps:
        v = scaled(p)
        if not all((-1)**i*ev(v,x)>0 for i,x in enumerate(nodes)):
            raise ArithmeticError("exact signs do not alternate")
    return roots

search = [(2,104),(3,92),(5,84),(11,76),(31,68),(101,60),
          (1009,52),(65537,44),(1000003,44)]
X = symbols("z")
for q,R in search:
    cache = {}
    count = 0
    for r,pairs in endpoint_rows(q,R):
        if r==6 and q==2:
            assert pairs[0][0]==[9765,81252,78335]
            assert pairs[1][0]==[16384,116960,92364]
        if r<25:
            continue
        for keep,pair in enumerate(pairs):
            key = keep,r%2
            try:
                cache[key] = certify(pair,q,cache.get(key,[None,None]))
            except ArithmeticError as err:
                print("Unresolved common separators:",q,r,keep,str(err),flush=True)
                # A failure to find separators is NOT a counterexample.
                ks = range(2,q+2) if q<=31 else sorted({2,3,(q+3)//2,q,q+1})
                for k in ks:
                    g = [a+(k-2)*((b-a)//(q-1)) for a,b in zip(*pair)]
                    p = Poly.from_list(g[::-1],X).sqf_part()
                    nr = p.count_roots(-oo,0)
                    print("exact square-free Sturm: k,deg,negative:",
                          k,p.degree(),nr,flush=True)
                    if nr!=p.degree():
                        print("CANDIDATE r,q,k,keep,gamma:",r,q,k,keep,g,flush=True)
                        raise SystemExit
                raise SystemExit
            count += q
    print("q, ranks, (kernel choice,k,rank) certified by exact shared signs:",
          q,(25,R),count,flush=True)
```
