```python
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, gcd, prod
from pathlib import Path
from tempfile import mkdtemp
import json
from pysat.solvers import Solver

out = Path(mkdtemp(prefix="two-projections-"))
H = {
    8: {-1:(0,3), 0:(-4,0,6), 1:(-1,2), 2:(0,)},
    14: {-5:(-5,5), -2:(-1,1), -1:(-2,-1,2), 1:(-2,-1,2),
         2:(-1,1), 5:(-5,5)}
}
H[10] = {**H[8], 0:(-4,-2,0,4,6)}
H[16] = {**H[14], -3:(-3,), 3:(3,)}
H[18] = {**H[16], -3:(-3,3), 3:(-3,3)}

def primitive(v):
    g = gcd(*v)
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x//g for x in v)

def sub(p,q):
    return tuple(a-b for a,b in zip(p,q))

def cross(p,q):
    a,b,c = p
    x,y,z = q
    return b*z-c*y, c*x-a*z, a*y-b*x

def dot(p,q):
    return sum(a*b for a,b in zip(p,q))

def secants(P):
    return sorted({primitive(sub(p,q)) for p,q in combinations(P,2)})

def groups(P, key):
    r = defaultdict(int)
    for i,p in enumerate(P):
        r[key(p)] |= 1 << i
    return tuple(sorted(r.values()))

def indices(m):
    while m:
        b = m & -m
        yield b.bit_length()  # SAT variables are one-based
        m ^= b

def occupied(part, m):
    return sum(bool(c & m) for c in part)

def fibre_polynomial(r,c,z):
    return sum((-1)**(i+j)*comb(r,i)*comb(c,j)*(1+z)**((r-i)*(c-j))
               for i in range(r+1) for j in range(c+1))

class Encoding:
    def __init__(self, solver, n):
        self.s = solver
        self.n = n
        self.cache = {}
        self.zero = self.new()
        self.s.add_clause([-self.zero])

    def new(self):
        self.n += 1
        return self.n

    def gate(self, op, args):
        args = tuple(sorted(args))
        k = (op,args)
        if k not in self.cache:
            v = self.new()
            if op == "xor":
                a,b = args
                clauses = [[a,b,-v],[-a,-b,-v],[a,-b,v],[-a,b,v]]
            elif op == "and":
                clauses = [[-v,a] for a in args] + [[v]+[-a for a in args]]
            else:
                clauses = [[v,-a] for a in args] + [[-v,*args]]
            for clause in clauses:
                self.s.add_clause(clause)
            self.cache[k] = v
        return self.cache[k]

    def xor(self, terms):
        xs = sorted(v for v,k in Counter(terms).items() if k%2)
        if not xs:
            return self.zero
        while len(xs)>1:
            xs = [self.gate("xor",xs[i:i+2]) for i in range(0,len(xs)-1,2)] + (
                xs[-1:] if len(xs)%2 else [])
        return xs[0]

    def even_classes(self, part, guard=None):
        # |S| is constrained even. Subtract occupied classes from |S|;
        # singleton classes cancel, and a two-point class contributes its AND.
        terms = []
        for mask in part:
            xs = list(indices(mask))
            if len(xs)==2:
                terms.append(self.gate("and",xs))
            elif len(xs)>2:
                terms.extend(xs)
                terms.append(self.gate("or",xs))
        self.s.add_clause(([] if guard is None else [-guard])+[-self.xor(terms)])

def run(a,b):
    A,B = H[a],H[b]
    assert A.keys()==B.keys()
    P = sorted((x,y,t) for t in A for x in A[t] for y in B[t])
    N = len(P)
    D = secants(P)
    L = {d:groups(P,lambda p:cross(p,d)) for d in D}
    total, signed = (prod(fibre_polynomial(len(A[t]),len(B[t]),z) for t in A)
                     for z in (1,-1))
    records = []
    linecuts, planecuts = set(),set()
    iterations = 0

    with Solver(name="g4") as s:
        enc = Encoding(s,N)
        plane_mode = enc.new()
        for axis,F in [(0,A),(1,B)]:
            for t,row in F.items():
                for x in row:
                    s.add_clause([i for i,p in enumerate(P,1) if p[axis]==x and p[2]==t])
        s.add_clause([-enc.xor(range(1,N+1))])
        while s.solve(assumptions=[-plane_mode]):
            iterations += 1
            X = {v for v in s.get_model() if 1<=v<=N}
            m = sum(1<<(v-1) for v in X)
            bad = [d for d in D if occupied(L[d],m)%2]
            if bad:
                for d in bad:
                    assert d not in linecuts
                    enc.even_classes(L[d])
                    linecuts.add(d)
                continue

            S = [P[i-1] for i in sorted(X)]
            ds = secants(S)
            lines = [(d,len({cross(p,d) for p in S})) for d in ds]
            assert len(S)%2==0 and all(n%2==0 for d,n in lines)
            normals = Counter(primitive(cross(d,e)) for d,e in combinations(ds,2))
            planes = [(u,len({dot(p,u) for p in S}),k) for u,k in sorted(normals.items())]
            assert sum(k for u,n,k in planes)==comb(len(ds),2)
            records.append(dict(points=S,size=len(S),lines=lines,planes=planes))
            for u,n,k in planes:
                if n%2 and u not in planecuts:
                    enc.even_classes(groups(P,lambda p:dot(p,u)),guard=plane_mode)
                    planecuts.add(u)
            # Exclude this exact support only during enumeration of line survivors.
            s.add_clause([plane_mode]+[-v if v in X else v for v in range(1,N+1)])

        all_even = [r for r in records if all(n%2==0 for u,n,k in r["planes"])]
        assert s.solve(assumptions=[plane_mode]) == bool(all_even)

    path = out / f"{a}-{b}.json"
    path.write_text(json.dumps(records))
    print("PAIR", (a,b), "variables",N, "supports",total, "even_size",(total+signed)//2,
          "line_cuts",len(linecuts),"models_examined",iterations,
          "line_survivors",len(records),
          "spanning_line_survivors",sum(all(n!=1 for u,n,k in r["planes"]) for r in records),
          "all_even",len(all_even),flush=True)
    for r in records:
        print("  points", r["points"], "line_count_hist",dict(Counter(n for d,n in r["lines"])),
              "plane_count_hist_by_secant_pair",dict(sorted(
                  (n,sum(k for u,v,k in r["planes"] if v==n))
                  for n in {v for u,v,k in r["planes"]})),
              "first_odd_normal",next(((u,n) for u,n,k in r["planes"] if n%2),None),
              flush=True)
        if r in all_even:
            print("COUNTEREXAMPLE_FULL_CERTIFICATE",json.dumps(r),flush=True)

for a,F in sorted(H.items()):
    Q = [(x,t) for t,row in F.items() for x in row]
    ds = secants(Q)
    hist = Counter(len({x*d[1]-t*d[0] for x,t in Q}) for d in ds)
    assert len(Q)==a and a%2==0 and all(n%2==0 for n in hist)
    print("PLANAR",a,"generic",a,"secant_count_hist",dict(sorted(hist.items())))
print("Exact survivor tables (normal, plane count, secant-pair multiplicity):",out,flush=True)
for pair in [(8,8),(8,10),(10,8),(10,10),(14,14),(16,16),(18,18)]:
    run(*pair)
```
