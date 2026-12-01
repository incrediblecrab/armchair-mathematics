```python
from functools import cache
from itertools import product
from math import comb
import sympy as sp
from sympy.polys.rings import ring

R, Q = ring("q", sp.ZZ)
q = sp.Symbol("q")
one, zero = R.one, R.zero

def rank(T):
    return sum(T) + T[7]

@cache
def hyperplanes(T):
    # Count hyperplanes by the restriction of one nonzero functional to
    # the seven line isotypic components and the exceptional-plane component.
    r, m = rank(T), T[7]
    n = (0,) + T[:7]
    axes = (1, 2, 4)
    ker = [m + sum(n[s] for s in range(1,8) if not s & a) for a in axes]
    exc = [(-1,one)]
    if m:
        v = Q**m-1
        exc += [(i,v) for i in range(3)] + [(3,(Q-2)*v)]
        if m > 1:
            exc.append((4,v*(Q**m-Q)))
    out = {}
    for bits in product(*[(0,1) if n[s] else (0,) for s in range(1,8)]):
        active = (0,) + bits
        wt = one
        for s in range(1,8):
            if active[s]:
                wt *= Q**n[s]-1
        for direction,w in exc:
            if not any(bits) and direction == -1:
                continue
            hits = [int(any(active[s] for s in range(1,8) if not s&a)
                        or direction not in (-1,i)) for i,a in enumerate(axes)]
            dirs = {i for i,a in enumerate(axes) if active[a]}
            if direction >= 0:
                dirs.add(direction)
            # Image of the relations among the three kernels under the three
            # evaluations of the functional, in the plane y1+y2+y3=0.
            rel_image = 2 if direction == 4 else min(2,len(dirs))
            span = r-n[7]-sum(hits)+rel_image
            k = [v-e for v,e in zip(ker,hits)]
            new = [0]*8
            for a in axes:
                new[a-1] = n[a]-active[a]
            new[6] = r-1-span
            new[7] = sum(k)-sum(new[a-1] for a in axes)-span
            for i,a in enumerate(axes):
                new[(7^a)-1] = k[i]-new[7]-sum(new[b-1] for b in axes if a!=b)
            U = tuple(new)
            assert min(U)>=0 and rank(U)==r-1
            out[U] = out.get(U,zero) + wt*w
    out = {U:w.exquo(Q-1) for U,w in out.items()}
    assert sum(out.values(),zero) == sum((Q**i for i in range(r)),zero)
    return out

@cache
def subspaces(T):
    r = rank(T)
    col = {}
    for H,w in hyperplanes(T).items():
        for U,v in subspaces(H).items():
            col[U] = col.get(U,zero)+w*v
    for U in col:
        # A fixed U occurs in [codim(U)]_q hyperplanes of T.
        col[U] = col[U].exquo(sum((Q**i for i in range(r-rank(U))),zero))
    col[T] = one
    return col

def allowed(T,mode):
    if T[6]:
        return False
    if mode == "open":
        return not T[2]
    if mode == "delete-C":
        return not (T[3] and sum(T)==T[2]+T[3])
    return True

def gamma(V,mode):
    keep = sorted((T for T in subspaces(V) if rank(T)<7 and allowed(T,mode)),key=rank)
    F = {}
    for T in keep+[V]:
        r = 7 if T==V else rank(T)
        if not r:
            F[T] = [one,zero,zero,zero]
            continue
        sums = [[zero]*4 for _ in range(r)]
        for U,n in subspaces(T).items():
            if U in F:
                row = sums[rank(U)]
                for j,v in enumerate(F[U]):
                    row[j] += n*v
        f = [zero]*4
        for k,row in enumerate(sums):
            g = r-k
            for j in range(4):
                f[j] += (-1)**(g+1)*sum(row[max(0,j-g):j+1],zero)
        F[T] = f
    h = F[V][:]
    for k,row in enumerate(sums):
        for j in range(7-k,4):
            h[j] += (-1)**(7-k)*row[j-(7-k)]
    G = []
    for j in range(4):
        G.append(h[j])
        for i in range(j,4):
            h[i] -= G[j]*comb(6-2*j,i-j)
    return G

def shifted_cert(f):
    p = sp.Poly.from_dict(f.to_dict(), q,domain=sp.ZZ).shift(2)
    return (p.degree(),min(p.all_coeffs()))

for a,b,c in [(1,2,5),(2,2,4)]:
    V = (a,b,0,c,0,0,0,0)
    for mode in ("full","open","delete-C"):
        G = gamma(V,mode)
        e = min(i for f in G for (i,) in f)
        A,B,C,D = [f.exquo(Q**e) for f in G]
        # Signs at 0, -1/2, -q/2 and -infinity.
        cuts = [A,-8*A+4*B-2*C+D,8*A-4*Q*B+2*Q**2*C-Q**3*D,D]
        discr = (B*C)**2-4*A*C**3-4*D*B**3-27*(A*D)**2+18*A*B*C*D
        print((a,b,c),mode,"q=2", [f(2) for f in G],
              "q power",e,"four sign certs",list(map(shifted_cert,cuts)),
              "discriminant cert",shifted_cert(discr),flush=True)
        if (a,mode)==(1,"delete-C"):
            print("minimum-margin case, q=3: G",[f(3) for f in G],flush=True)
```
