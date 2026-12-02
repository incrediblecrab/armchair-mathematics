```python
import tempfile, pathlib, time
work = pathlib.Path(tempfile.mkdtemp(prefix="wilson_exact_"))
source = r'''
import itertools, math, json, time
from functools import cache
from pathlib import Path
import numpy as np

def parts(n, cap=None):
    if not n:
        yield ()
        return
    for a in range(min(n, n if cap is None else cap), 0, -1):
        for r in parts(n-a, a):
            yield (a,) + r

prior = {(3,3,2), (4,3,1), (4,3,2)}
def pending(mu):
    return len(mu) >= 2 and mu[0] >= 3 and mu[1] >= 2 and mu not in prior

def bounds(mu):
    return sum(a*(a-1)//2 for a in mu), sum(i*a for i,a in enumerate(mu,1))

def below(lam, mu):
    return all(sum(lam[:i]) <= sum(mu[:i]) for i in range(1,len(lam)+1))

@cache
def pmon(rho, alpha):
    if not rho:
        return int(not alpha)
    r = rho[0]
    v = 0
    for i,a in enumerate(alpha):
        if a >= r:
            beta = alpha[:i] + alpha[i+1:] + ((a-r,) if a>r else ())
            v += pmon(rho[1:], tuple(sorted(beta, reverse=True)))
    return v

@cache
def character(lam, rho):
    if not rho:
        return int(not lam)
    r, l = rho[0], len(lam)
    beta = tuple(a+l-1-i for i,a in enumerate(lam))
    v = 0
    for i,b in enumerate(beta):
        c = b-r
        if c < 0 or c in beta:
            continue
        sign = (-1)**sum(c < x < b for x in beta)
        new = sorted(beta[:i]+beta[i+1:]+(c,), reverse=True)
        nu = tuple(x-l+1+j for j,x in enumerate(new) if x-l+1+j)
        v += sign*character(nu, rho[1:])
    return v

def prepare(n):
    P = list(parts(n))
    allmask = (1<<n)-1
    ends, children, masks, groups = [0,0], [], [], []
    @cache
    def choices(mask, r):
        if mask.bit_count() == r:
            return (mask,)
        bits = [1<<i for i in range(n) if mask>>i & 1]
        return tuple(map(sum, itertools.combinations(bits, r)))
    @cache
    def node(mask, alpha):
        if not alpha:
            return 0
        T = choices(mask, alpha[0])
        ch = [node(mask^g,alpha[1:]) for g in T]
        idx = len(ends)-1
        children.extend(ch)
        masks.extend([mask]*len(T))
        groups.extend(T)
        ends.append(len(children))
        return idx
    roots = [node(allmask,alpha) for alpha in P]
    rows = [[(j,pmon(P[j],a)) for j in range(i+1,len(P)) if pmon(P[j],a)]
            for i,a in enumerate(P)]
    diagonals = [pmon(a,a) for a in P]
    chars = [[(j,character(a,r)) for j,r in enumerate(P) if character(a,r)] for a in P]
    node.cache_clear()
    choices.cache_clear()
    return (P, ends, children, np.asarray(masks,dtype=np.int32),
            np.asarray(groups,dtype=np.int32), roots, rows, diagonals, chars)

def exact_div(a,b):
    v,r = divmod(a,b)
    assert r == 0
    return v

def reconstruct(mu, prep):
    P, ends, children, masks, groups, roots, rows, diagonals, chars = prep
    n, (D,B) = sum(mu), bounds(mu)
    fact = math.factorial(n)
    bound = (1<<n)*fact**2
    byte = (bound.bit_length()+1+7)//8
    w, stride = 8*byte, D+1
    allmask = (1<<n)-1
    cells = [(r,c) for r in reversed(range(len(mu))) for c in range(mu[r])]
    pc = np.array([a.bit_count() for a in range(1<<n)],dtype=np.int32)
    used = allmask ^ np.arange(1<<n,dtype=np.int32)
    exponent = np.zeros(len(masks),dtype=np.int32)
    extra, leading = 0,1
    for i,(r,c) in enumerate(cells):
        arm = mu[r]-c-1
        L = 1+sum(a>c for a in mu[r+1:])
        attacks = sum(1<<j for j,(s,d) in enumerate(cells)
                      if (s==r and d>c) or (s==r-1 and d<c))
        loc = pc[used & attacks]
        if r:
            south = cells.index((r-1,c))
            loc = loc + (arm+stride*L)*((used & (1<<south))==0)
            extra += arm
        exponent += ((groups>>i)&1)*loc[masks]
        leading *= 1-(1<<(w*(arm+stride*L)))
    shifts = (w*exponent).tolist()
    values = [1]
    for j in range(1,len(ends)-1):
        values.append(sum(values[children[z]] << shifts[z]
                          for z in range(ends[j],ends[j+1])))
    # inv = attacking inversions - sum of arms at descents.
    # The extra q^extra replaces arm penalties by credits at nondescent cells.
    # The t exponent is n(mu)-maj, as required in the first equality of (2.4).
    h = [exact_div(values[j],1<<(w*extra)) for j in roots]
    del values, shifts
    v = [0]*len(P)
    for i in reversed(range(len(P))):
        v[i] = exact_div(fact*h[i]-sum(c*v[j] for j,c in rows[i]),diagonals[i])
    for i,rho in enumerate(P):
        for r in rho:
            v[i] -= v[i] << (w*stride*r)
    sch = [exact_div(sum(c*v[j] for j,c in row),fact) for row in chars]
    assert sch[P.index(mu)] == leading
    assert all(not z or below(a,mu) for a,z in zip(P,sch))
    Lams = [a for a in P if below(a,mu)]
    count = stride*(B+1)
    base, mid = 1<<w, 1<<(w-1)
    offset = mid*((1<<(w*count))-1)//(base-1)
    arrays = []
    for a,z in zip(P,sch):
        if below(a,mu):
            data = (z+offset).to_bytes(byte*count,"little")
            digits = [int.from_bytes(data[i:i+byte],"little")-mid
                      for i in range(0,len(data),byte)]
            assert max(map(abs,digits)) <= bound
            arrays.append(digits)
    C = np.array(arrays,dtype=object).reshape(len(Lams),B+1,stride).transpose(1,2,0)
    return C

def quotient(mu,C,m):
    n,(D,B) = sum(mu),bounds(mu)
    L = C.shape[2]
    A = np.zeros((B*m+D+1,L),dtype=object)
    for j,block in enumerate(C[::-1]):
        A[j*m:j*m+D+1] += block
    if n%2:
        A = -A
    for _ in range(n):
        A = np.cumsum(A,axis=0)
    assert not np.any(A[-n:]), ("nonzero remainder",mu,m)
    A = A[:-n]
    if np.any(A<0):
        d,l = map(int,np.argwhere(A<0)[0])
        lam = [a for a in parts(n) if below(a,mu)][l]
        raise ArithmeticError(("negative coefficient",mu,m,lam,d,int(A[d,l])))
    return A

def tail(mu,C):
    n,(D,B) = sum(mu),bounds(mu)
    L = C.shape[2]
    fixed, tri = [], [[] for _ in range(n)]
    for k in range(n):
        m = D+1+k
        A = quotient(mu,C,m)
        V = np.zeros(((B+1)*m,L),dtype=object)
        V[:len(A)] = A
        V = V.reshape(B+1,m,L)
        fixed.append(V[:,:D].copy())
        for i in range(k+1):
            tri[i].append(V[:,D+i].copy())
    # These n distinct m also certify divisibility for all m: each order-r
    # derivative of the numerator at q=1 has degree at most r in m.
    stats = [[0,0,0],[0,0,0]]  # positive, negative, total
    lead = []
    def record(which,order,U):
        pos,neg = int(np.count_nonzero(U>0)),int(np.count_nonzero(U<0))
        v = stats[which]
        v[0] += pos; v[1] += neg; v[2] += U.size
        if neg and not lead:
            ix = tuple(map(int,np.argwhere(U<0)[0]))
            lead.append((which,order,ix,int(U[ix])))
    F = np.stack(fixed)
    for a in range(n):
        record(0,a,F[0])
        F = np.diff(F,axis=0)
    T = [np.stack(row) for row in tri]
    for a in range(n):
        R = T[0]
        for b in range(n-a):
            record(1,(a,b),R[0])
            R = np.diff(R,axis=0)
        T = [T[i+1]-T[i][:-1] for i in range(len(T)-1)]
    return stats,lead

def tag(mu):
    return "_".join(map(str,mu))

def run(root, seconds=230):
    root = Path(root)
    start = time.monotonic()
    shapes = [a for n in range(1,13) for a in parts(n) if pending(a)]
    assert len(shapes)==165
    first = (3,3,2,1)
    for n in range(5,13):
        prep = None
        for mu in (a for a in shapes if sum(a)==n):
            log = root/("m_"+tag(mu)+".json")
            if log.exists():
                continue
            if time.monotonic()-start > seconds:
                print("Finite stage paused before",mu,flush=True)
                return
            if prep is None:
                prep = prepare(n)
            C = reconstruct(mu,prep)
            D,B = bounds(mu)
            counts = []
            for m in range(4,D+1):
                Q = quotient(mu,C,m)
                counts.append([m,int(np.count_nonzero(np.any(Q,axis=0))),
                                int(np.count_nonzero(Q))])
            if mu == first:
                print("Priority shape finite [m, nonzero Schur polynomials, positive scalars]:",
                      counts,flush=True)
            small = max(map(abs,C.flat)) < (1<<63)
            np.savez_compressed(root/("c_"+tag(mu)+".npz"),c=C.astype(np.int64) if small else C)
            log.write_text(json.dumps(counts))
        del prep
        counts = [row for mu in shapes if sum(mu)==n
                  for row in json.loads((root/("m_"+tag(mu)+".json")).read_text())]
        print("Finite n, specializations, nonzero Schur polynomials, positive scalars:",
              n,len(counts),sum(r[1] for r in counts),sum(r[2] for r in counts),flush=True)
    for mu in [first]+[a for a in shapes if a!=first]:
        log = root/("t_"+tag(mu)+".json")
        if log.exists():
            continue
        if time.monotonic()-start > seconds:
            print("Tail stage paused before",mu,flush=True)
            return
        with np.load(root/("c_"+tag(mu)+".npz"),allow_pickle=True) as f:
            stats,lead = tail(mu,f["c"].astype(object))
        log.write_text(json.dumps([stats,lead]))
        if mu == first or lead:
            print("Tail",mu,"[positive, negative, total] fixed/quadrant:",stats,
                  "first negative difference (not a counterexample):",lead,flush=True)
    print("All requested shapes finished.",flush=True)
'''
(work/"experiment.py").write_text(source)
print("Private experiment directory:",str(work),flush=True)
exec(compile(source,str(work/"experiment.py"),"exec"))
run(work)
```
