```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

E = list(combinations(range(5), 2))
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def edge(A,u,v):
    A[u] |= 1<<v
    A[v] |= 1<<u

def seed(h):
    A = [0]*11
    for t in range(1,6):
        edge(A,0,t)
        edge(A,t,t+5)
    for k,(i,j) in enumerate(E):
        if not (h>>k&1):
            edge(A,i+1,j+1)
    return A

def add(A,m):
    return [a | ((m>>v&1)<<len(A)) for v,a in enumerate(A)]+[m]

def paths(A,limit):
    n = len(A)
    out = []
    def rec(v,av,p):
        if len(p)==6:
            if p[0]<v:
                out.append(p)
            return
        for t in bits(av&A[v]):
            rec(t,av&~A[v],p+(t,))
            if len(out)>=limit:
                return
    for v in range(n):
        rec(v,((1<<n)-1)^(1<<v),(v,))
        if len(out)>=limit:
            break
    return out

bad = {}
for p in permutations(range(6)):
    e = {tuple(sorted(z)) for z in zip(p,p[1:])}
    k = sum((q in e)<<i for i,q in enumerate(E))
    b = sum(((i,5) in e)<<i for i in range(5))
    bad.setdefault(k,set()).add(b)

@lru_cache(None)
def cols(n):
    full = (1<<(1<<n))-1
    return full,[full//((1<<(1<<v))+1)<<(1<<v) for v in range(n)]

@lru_cache(None)
def exclude(n,S,k):
    full,Y = cols(n)
    ret = 0
    for m in bad[k]:
        b = full
        for j,v in enumerate(S):
            b &= Y[v] if m>>j&1 else ~Y[v]
        ret |= b
    return ret

def types(A):
    n = len(A)
    full,Y = cols(n)
    b = (Y[1]|Y[2]|Y[3]|Y[4]|Y[5]) & ~Y[0]
    for S in combinations(range(n),5):
        k = sum(((A[i]>>j)&1)<<a for a,(i,j) in enumerate(combinations(S,2)))
        if k in bad:
            b &= ~exclude(n,S,k)
    return list(bits(b))

def star_moves(A,C,r):
    Dset = []
    for a,b in E:
        D = (0,a+1,b+1)
        if any(all(v==w or (A[v]>>w&1) for v,w in zip(C,p))
               for p in permutations(D)):
            Dset.append(D)
    return Dset

# An attacked switch forces a move to y; every possible subsequent
# leaf-to-r push forces a move to z. Each role may be a clone of a
# previously named vertex: projection onto the original is permitted.
def solve_switches(A,C,seconds=8):
    n = len(A)
    r = n-1
    ds = star_moves(A,C,r)
    X = types(A)
    roles = []
    required = {}
    attacks = c4 = 0
    def role(on,off):
        dom = [m for m in X if m&on==on and not m&off]
        roles.append(dom)
        return n+len(roles)-1
    for D in ds:
        hit = [t for t in D[1:] if A[r]>>t&1]
        if not hit:
            continue  # r itself can pass at this horizon
        attacks += 1
        y = role(1<<r,sum(1<<v for v in D))
        for t in hit:
            i = next(v for v in D[1:] if v!=t)
            # i can be a newly occupied guard. The P6 argument only
            # works if r misses i, as well as i missing t.
            force = not (A[i] & ((1<<r)|(1<<t)))
            z = role((1<<t) if force else 0,(1<<r)|1|(1<<i))
            required[y,z] = 1
            c4 += int(force)
    if any(not d for d in roles):
        return "UNSAT-domain",0,attacks,c4,None
    nv = n+len(roles)
    def vid(u,v):
        u,v = sorted((u,v))
        return 1+v*(v-1)//2+u
    var = nv*(nv-1)//2
    cnf = []
    for i,d in enumerate(roles,n):
        dsels = []
        for m in d:
            var += 1
            dsels.append(var)
            cnf.extend([ -var, vid(i,j) if m>>j&1 else -vid(i,j)] for j in range(n))
        cnf.append(dsels)
    for (u,v),val in required.items():
        cnf.append([vid(u,v) if val else -vid(u,v)])
    stop = monotonic()+seconds
    with Solver(name="glucose4",bootstrap_with=cnf) as sat:
        rounds = 0
        while monotonic()<stop:
            if not sat.solve():
                return "UNSAT-joint",rounds,attacks,c4,None
            model = set(i for i in sat.get_model() if i>0)
            B = list(A)+[0]*len(roles)
            for v in range(n,nv):
                for u in range(v):
                    if vid(u,v) in model:
                        edge(B,u,v)
            pp = paths(B,120)
            if not pp:
                return "SAT",rounds,attacks,c4,B
            for p in pp:
                cut = []
                for i,u in enumerate(p):
                    for j in range(i+1,6):
                        v = p[j]
                        if max(u,v)>=n:
                            cut.append((-1 if j==i+1 else 1)*vid(u,v))
                assert cut
                sat.add_clause(cut)
            rounds += 1
    return "unresolved-time",rounds,attacks,c4,None

data = {
    15:((0,1,2),[8,16,24,32,40,48,56,264,528,1056]),
    31:((0,1,2),[8,16,24,32,40,48,56,264,528,1056]),
    63:((0,1,3),[4,16,32,36,48,132,528,1056]),
    126:((0,1,3),[4,16,32,48,132,528,1056]),
    127:((0,1,3),[4,16,32,48,132,528,1056]),
    191:((0,1,2),[8,16,32,40,48,56,264,528,1056]),
    207:((0,1,2),[8,16,24,32,40,48,56,264,528,1056]),
    254:((0,1,3),[4,16,32,48,132,528,1056]),
    255:((0,1,3),[4,16,32,48,132,528,1056]),
    495:((0,2,4),[2,8,32,66,264,1056]),
    511:((0,1,4),[4,8,12,32,132,264,1056]),
    1023:((0,1,2),[8,16,24,32,40,48,56,264,528,1056])
}
tot = Counter()
start = monotonic()
example = None
for h,(C,ms) in data.items():
    A = seed(h)
    aut = []
    for p in permutations(range(1,6)):
        q = (0,)+p+tuple(v+5 for v in p)
        if {q[v] for v in C}==set(C) and all(
            (A[u]>>v&1)==(A[q[u]]>>q[v]&1) for u,v in combinations(range(11),2)):
            aut.append(q)
    row = []
    for m in ms:
        orb = {sum(1<<q[v] for v in bits(m)) for q in aut}
        assert orb<=set(ms)
        if m!=min(orb):
            continue
        if monotonic()-start>255:
            status,z,a,f,B = "unresolved-time",0,0,0,None
        else:
            status,z,a,f,B = solve_switches(add(A,m),C,seconds=3)
        row.append((m,len(orb),status,z,a,f))
        tot[status] += len(orb)
        if B is not None and (example is None or f>example[0]):
            example = (f,h,C,m,[a&((1<<v)-1) for v,a in enumerate(B)])
    print(h,"(mask,orbit,status,cut rounds,attacked switches,forced C4s)",row,flush=True)
print("ROOT TOTALS",dict(tot))
print("strongest local realization, NOT a game certificate:",example)
```
