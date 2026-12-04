```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# At q=8, retain the marks and short terms while restricting only the
# effective long digits to even values. SAT asks whether any automorphism
# can defeat ALL such choices, including both choices of an order-2
# effective short digit in the second atom. Work with the target directly.
def lin(cols):
    v = [0]
    for c in cols:
        v += [x ^ c for x in v]
    return v

def run(r, m):
    q, n = 8, 1 << r
    target = r*q
    wt = np.array([x.bit_count() for x in range(n)])
    V = np.arange(n)
    perms = [lin([1 << i for i in p]) for p in permutations(range(r))]
    forms = range(n) if m == 4 else range(1)  # 2*h*y vanishes mod 2
    seen = set()
    bad = Counter()
    classes = 0
    examples = {}
    def var(k,i):
        return 1+(k-1)*r+i
    def gate(k,f):
        return 1+(2*n-1)*r+2*k+f
    xor = []
    for k in range(1,2*n):
        bit = k & -k
        if k == bit:
            continue
        for i in range(r):
            a,b,z = var(bit,i),var(k^bit,i),var(k,i)
            xor.extend([[-a,-b,-z],[a,b,-z],[a,-b,z],[-a,b,z]])

    for cols in combinations(range(1,n),r):
        if cols in seen:
            continue
        M = np.array(lin(cols))
        if len(set(M)) != n:
            continue
        orbit = {tuple(sorted(p[c] for c in cols)) for p in perms}
        seen.update(orbit)
        mass = len(orbit)
        classes += 1
        if M[-1] == n-1:
            continue  # take four of every ordinary long term on both sides
        good = {}
        # Effective long digits are 2*x and 2*y with y=b+2*t.
        # For a given high carry c, x=M*b (low) and M*t xor c (high).
        for b in range(n):
            mb = int(M[b])
            carry = sum((((-sum((col>>i)&1 for j,col in enumerate(cols)
                                 if b>>j&1)) % 4) >> 1) << i for i in range(r))
            hi = (V[:,None] ^ carry) ^ M[None,:]
            W = wt[b]+wt[mb]+2*(wt[V][None,:]+wt[hi])
            Z = 2*r-wt[b|V][None,:]-wt[mb|hi]
            for s in (0,m//2):
                k = b + (n if s else 0)
                for f in (0,1):
                    a = (-s-2*f) % m  # effective first short digit
                    L = a+s+2*W
                    # Selecting a mark subtracts one from every digit
                    # cyclically and adds the mark's own length.
                    both = L - 2*r + m*(int(a==0)+int(s==0)) + 8*Z
                    good[k,f] = np.any((L==target)|(both==target),axis=1)
        if good[0,0][0]:
            continue
        clauses = list(xor)
        for k in range(1,2*n):
            for f in (0,1):
                for H in np.flatnonzero(good[k,f]):
                    clauses.append([-gate(k,f)]+[
                        -var(k,i) if H>>i&1 else var(k,i) for i in range(r)])
        with Solver(name='g4',bootstrap_with=clauses) as solver:
            for h in forms:
                F = [(int(wt[b & h])&1) for b in range(n)]
                for limit in (n,2*n):
                    if any(good[k,F[k%n]].all() for k in range(1,limit)):
                        break
                    if not solver.solve(assumptions=[gate(k,F[k%n]) for k in range(1,limit)]):
                        break
                    bad[limit] += mass
                    if limit == 2*n and len(examples)<3 and cols not in examples:
                        model = set(solver.get_model())
                        A = np.array([[((col>>i)&1)+2*int(var(1<<j,i) in model)
                                       for j,col in enumerate(cols)] for i in range(r)])
                        C = np.array([int(var(n,i) in model) for i in range(r)])
                        P = np.empty((r+1,r+1),dtype=int)
                        P[0] = [1]+[(h>>j)&1 for j in range(r)]
                        P[1:,0] = (q//m)*C
                        P[1:,1:] = A
                        d = np.array([m]+[q]*r)
                        y = np.indices(tuple(d)).reshape(r+1,-1).T
                        x = (-y@P.T) % d
                        from math import comb
                        def profile(g, mark):
                            digits = (g-mark)%d
                            length = digits.sum(axis=1)+mark
                            weights = np.ones(len(g),dtype=object)
                            for i,di in enumerate(d):
                                w = np.array([comb(int(di)-1,j) for j in range(di)],dtype=object)
                                weights *= w[digits[:,i]]
                            return length,weights
                        N = restricted = 0
                        mask = ((y[:,0]%(m//2))==0)&np.all(y[:,1:]%2==0,axis=1)
                        for lx,wx in (profile(x,0),profile(x,1)):
                            for ly,wy in (profile(y,0),profile(y,1)):
                                hit = (lx+ly)==target
                                restricted += np.count_nonzero(hit&mask)
                                N += sum(wx[hit]*wy[hit])
                        assert restricted == 0
                        examples[cols] = (P.tolist(),int(N))
                        print("restricted failure checked with full indexed N:",examples[cols],flush=True)
    total = len(seen)*len(forms)
    print("G =",[m]+[q]*r,"D =",target-1,"target =",target,
          "parity classes =",classes,"(unordered parity basis, relevant short form) pairs =",total)
    print("all lifts covered with second effective short digit 0:",total-bad[n])
    print("all lifts covered allowing second effective short digit 0 or m/2:",total-bad[2*n],
          "; unresolved:",bad[2*n],flush=True)
for r,m in ((3,2),(5,4)):
    run(r,m)
```
