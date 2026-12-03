```python
from itertools import combinations
from math import gcd, isqrt
from time import monotonic
from pysat.solvers import Solver

# First try the stronger search: allow a symmetric quadruple only if
# we have an actual rational point with x>0, not just a failed rank bound.
def squarefree_divisors(n):
    ds = [1]
    p = 2
    while p*p <= n:
        if n%p == 0:
            while n%p == 0:
                n //= p
            ds += [p*d for d in ds]
        p += 1
    if n > 1:
        ds += [n*d for d in ds]
    return sorted(ds)

def witness(b,c):
    # z = D*m²/n² on z(z+b²)(z+c²); the point (0,0) sends
    # z to (bc)²/z. Thus it suffices to find 0 < z < bc.
    for n in range(1,17):
        n2 = n*n
        for D in squarefree_divisors(b*c):
            if gcd(D,n) != 1:
                continue
            for m in range(1,min(250,isqrt((b*c*n2-1)//D))+1):
                if gcd(m,n) != 1:
                    continue
                a = D*m*m
                t = D*(a+b*b*n2)*(a+c*c*n2)
                if isqrt(t)**2 == t:
                    return D,m,n

good = {}
for b in range(1,28):
    for c in range(b+1,57-b):
        if gcd(b,c)==1:
            w = witness(b,c)
            if w:
                good[b,c] = w
print("symmetric primitive types with positive-x certificate:",len(good),flush=True)

masks = [int(x,16) for x in
         "86483d0735a37c 282808082a888 129040901b09b0 a2088088002a0 983588283900 800080880800 1483002583300 2002aaa22200 c00124980800 8000000 91009a12000 82000802000 120ab0000 88000000 20000000000 2080a80000 331a500000 800000 2408300000 280000000 a0000000 0 30a000000 0 98000000 0 30000000".split()]
assert not any(masks[b-1] >> c & 1 for b,c in good)
other = {(5,8,9),(7,15,16),(9,24,25),(11,35,36),(13,48,49),
         (16,21,25),(24,45,49),(27,32,35),(33,40,49)}

cnf = [[1],[57]]  # Search span exactly 56 first, with both endpoints.
nv = 57
def clause(*ls):
    if any(v is True for v in ls):
        return
    cnf.append([v for v in ls if v is not False])
def neg(v):
    return not v if type(v) is bool else -v

# Longest length with each known upper bound. A prefix table shares all
# overlapping windows and also handles short residue classes at the boundary.
caps = [(4,3),(7,4),(12,5),(15,6),(22,7),(26,8),(35,9),(40,10),(51,11),(52,12)]
for step in range(1,19):
    for r in range(step):
        seq = list(range(r+1,58,step))
        n = len(seq)
        if n < 4:
            continue
        if n < 7:
            for i in range(n-3):
                cnf.append([-v for v in seq[i:i+4]])
            continue
        pref = [[True]+[False]*14]
        for j,v in enumerate(seq,1):
            a = pref[-1]
            row = [True]
            for k in range(1,15):
                if k > j:
                    row.append(False)
                    continue
                nv += 1
                w = nv
                row.append(w)
                # w <=> a[k] or (a[k-1] and v).
                clause(neg(a[k]),w)
                clause(neg(a[k-1]),-v,w)
                clause(-w,a[k],a[k-1])
                clause(-w,a[k],v)
            pref.append(row)
        if step==1:
            clause(pref[n][13])
            clause(neg(pref[n][14]))
        for L,K in caps:
            L = min(L,n)
            if L<=K:
                continue
            for i in range(n-L+1):
                for t in range(min(i,13-K)+1):
                    clause(neg(pref[i+L][t+K+1]),pref[i][t+1])

strict = []
for i,j,k,l in combinations(range(57),4):
    b,c,d = j-i,k-i,l-i
    h = gcd(gcd(b,c),d)
    b,c,d = b//h,c//h,d//h
    cl = [-i-1,-j-1,-k-1,-l-1]
    if b+c==d:
        if masks[b-1] >> c & 1:
            cnf.append(cl)
        elif (b,c) not in good:
            strict.append(cl)
    elif (b,c,d) in other:
        strict.append(cl)
print("SAT variables, base clauses, additional conservative clauses:",
      nv,len(cnf),len(strict),flush=True)

for name,extra in [("only demonstrably unobstructed types",strict),
                   ("only certified obstructions forbidden",[])]:
    with Solver(name="glucose4",bootstrap_with=cnf+extra) as solver:
        solver.conf_budget(180000)
        t = monotonic()
        result = solver.solve_limited()
        print(name,result,"seconds",round(monotonic()-t,2),flush=True)
        if result is not True:
            continue
        S = tuple(v-1 for v in solver.get_model() if 1<=v<=57)
        print("support",S)
        assert len(S)==13
        for d in range(1,19):
            for i in range(57):
                for L,K in caps:
                    assert sum(x in S for x in range(i,min(57,i+L*d),d))<=K
        syms,unresolved = {},[]
        for i,j,k,l in combinations(S,4):
            h = gcd(gcd(j-i,k-i),l-i)
            b,c,d = (j-i)//h,(k-i)//h,(l-i)//h
            if b+c==d and (b,c) in good:
                syms[b,c] = good[b,c]
            elif b+c==d or (b,c,d) in other:
                unresolved.append((i,j,k,l))
        print("symmetric witness dictionary (b,c):(D,m,n)",sorted(syms.items()))
        print("unresolved quadruples",unresolved,flush=True)
        break
```
