```python
from itertools import combinations, permutations, product
from hashlib import sha256
from pysat.solvers import Glucose4, Minisat22

def certify_pair(a,b):
    cnf = []
    add = cnf.append
    def P(i,j): return 1+3*((i%a)*b+j%b)
    def M(i,j): return P(i,j)+1
    def H(i,j): return P(i,j)+2
    for i,j in product(range(a),range(b)):
        vals = [P(i,j),M(i,j),H(i,j)]
        add(vals)
        for u,v in combinations(vals,2): add([-u,-v])
    # Holes are equal-class pairs. No class has four vertices,
    # and consecutive backbone vertices cannot belong to one class.
    for i in range(a):
        for js in combinations(range(b),3): add([-H(i,j) for j in js])
        for j in range(b): add([-H(i,j),-H(i,j+1)])
    for j in range(b):
        for ii in combinations(range(a),3): add([-H(i,j) for i in ii])
        for i in range(a): add([-H(i,j),-H(i+1,j)])
    for i,j in product(range(a),range(b)):
        for t in range(a):
            if t==i: continue
            for u in range(b):
                if u!=j: add([-H(i,j),-H(t,j),-H(i,u)])

    # Both orders fail: a ++ and a -- under S(i,j)=(i+1,j-1).
    # Independent rotations place the first ++ at (0,0).
    add([P(0,0)]); add([P(1,-1)])
    witnesses = []
    for i,j in product(range(a),range(b)):
        v = 3*a*b+len(witnesses)+1
        witnesses.append(v)
        add([-v,M(i,j)]); add([-v,M(i+1,j-1)])
    add(witnesses)

    # After cutting k backbone arcs on each side, label each path by
    # its tail index in A or B. f is the matching A->B; nxt is the
    # single k-cycle traversed on A by following two successive jumps.
    for k in (1,2,3):
        cycles = []
        for tail in permutations(range(1,k)):
            z = (0,)+tail
            cycles.append(dict(zip(z,z[1:]+z[:1])))
        for A in combinations(range(a),k):
            for B in combinations(range(b),k):
                for f in permutations(range(k)):
                    left = [-P(A[i],B[f[i]-1]+1) for i in range(k)]
                    for nxt in cycles:
                        add(left+[-M(A[nxt[i]-1]+1,B[f[i]]) for i in range(k)])

    with Glucose4(bootstrap_with=cnf,with_proof=True) as s:
        assert s.solve() is False, (a,b)
        proof = s.get_proof()
    steps = 0
    with Minisat22(bootstrap_with=cnf) as r:
        for line in proof:
            if line.startswith("d"): continue
            row = list(map(int,line.split()))
            assert row[-1]==0
            cl = row[:-1]
            assert not r.propagate(assumptions=[-u for u in cl])[0], (a,b,line)
            r.add_clause(cl)
            steps += 1
        assert not r.propagate()[0], (a,b)
    print("pair",a,b,"clauses",len(cnf),"RUP additions",steps,
          sha256("\n".join(proof).encode()).hexdigest(),flush=True)
    return steps

sizes = [(a,b) for a in range(3,8) for b in range(a,13)
         if a+b<=12 or a+b==15]
print("certified pair types",len(sizes),"total RUP additions",
      sum(certify_pair(a,b) for a,b in sizes))
```
