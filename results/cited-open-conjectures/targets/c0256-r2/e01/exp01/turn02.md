```python
from itertools import combinations_with_replacement as cwr, combinations, product
from math import gcd
from multiprocessing import get_context
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def cube(q, x, y, z):
    return {s % q for s in (x, y, z, x+y, x+z, y+z, x+y+z)}

def interval_witness(A, q, m):
    H = q//m
    runs = []
    for r in range(m):
        v = [i for i in range(H) if r+m*i in A]
        pieces = []
        for i in v:
            if pieces and pieces[-1][1]+1 == i:
                pieces[-1] = (pieces[-1][0], i)
            else:
                pieces.append((i,i))
        runs.append(pieces)
    def lifted(s, k):
        carry, r = divmod(s, m)
        for l,u in runs[r]:
            for j in range((carry+k*(H-1))//H+1):
                lo, hi = max(0,l+j*H-carry), min(k*(H-1),u+j*H-carry)
                if lo <= hi:
                    yield lo, hi
    for a,b,c in cwr(range(m),3):
        lists = [runs[a],runs[b],runs[c],
                 list(lifted(b+c,2)),list(lifted(a+c,2)),
                 list(lifted(a+b,2)),list(lifted(a+b+c,3))]
        for X,Y,Z,BC,AC,AB,T in product(*lists):
            for t in range(max(T[0], X[0]+Y[0]+Z[0]),
                           min(T[1], X[1]+Y[1]+Z[1])+1):
                L = [max(i[0],t-j[1]) for i,j in zip((X,Y,Z),(BC,AC,AB))]
                U = [min(i[1],t-j[0]) for i,j in zip((X,Y,Z),(BC,AC,AB))]
                if all(l<=u for l,u in zip(L,U)) and sum(L)<=t<=sum(U):
                    rem = t-sum(L)
                    for i in range(3):
                        add = min(rem,U[i]-L[i])
                        L[i] += add
                        rem -= add
                    xyz = tuple(r+m*i for r,i in zip((a,b,c),L))
                    assert cube(q,*xyz) <= A
                    return xyz
    return None

def main():
    q,m,k = 128,32,81
    tight = {r for r in range(q) if r%8 in (1,3,4,5,7)}
    print("interval oracle boundary check",len(tight),interval_witness(tight,q,m),
          "after adding residue 2",interval_witness(tight|{2},q,m),flush=True)

    # The even subgroup has at most 40 selected; Proposition 2 rules out >=43 odds.
    # An even doubling pair must exist: without one, adjacent even-layer
    # densities sum to <=1, including the terminal layer (0 absent).
    # Together with 2*alpha0+alpha1<=2 and alpha0<=3/4 the paper's claim
    # bounds the size by 80.  For a pair a,2a the odds on every step-a
    # cycle avoid three consecutive positions; length d allows floor(2d/3).
    # Thus only orders 32 and 64 survive. Normalize a by an odd unit.
    # This preserves cyclic intervals of length-4 fibers since u=+/-1 mod 4.
    short = set()
    for x in range(1,q):
        for z in range(1,q):
            e = cube(q,x,x,z)
            if 0 not in e:
                short.add(tuple(sorted(e)))
    short = sorted(short,key=lambda e:(len(e),e))
    print("order/cap",[(d,(64//d)*(2*d//3)) for d in (2,4,8,16,32,64)],
          "repeated-generator nonzero edges",len(short),flush=True)
    for arcs in (True,False):
        for o,a in product((41,42),(2,4)):
            start = monotonic()
            clauses = [[-1],[a+1],[2*a+1]]
            top = q
            def card(R,b,eq=False):
                nonlocal top
                enc = (CardEnc.equals if eq else CardEnc.atmost)(
                    lits=[r+1 for r in R], bound=b, top_id=top,
                    encoding=EncType.totalizer)
                clauses.extend(enc.clauses)
                top = max(top,enc.nv)
            card(range(1,q,2),o,True)
            card(range(0,q,2),k-o,True)
            card(range(2,q,4),64-o)
            for step in (4,8,16,32,64):
                card(range(0,q,step),5*(q//step)//8)
            for b in range(2,q,2):
                d = q//gcd(q,b)
                if (64//d)*(2*d//3)<o:
                    clauses.append([-(b+1),-(2*b%q+1)])
            if arcs:
                for r in range(m):
                    v = [1+r+m*i for i in range(4)]
                    clauses += [[-v[0],v[1],-v[2],v[3]],
                                [v[0],-v[1],v[2],-v[3]]]
            clauses += [[-(r+1) for r in e] for e in short]
            # With a and 2a fixed, every cube containing them as generators
            # simplifies. Start with these and separate remaining cubes exactly.
            for x,y in cwr(range(1,q),2):
                for b in (a,2*a):
                    e = cube(q,b,x,y)
                    if 0 not in e:
                        clauses.append([-(r+1) for r in sorted(e-{a,2*a})])
            print("start", "mod32-arcs" if arcs else "unrestricted",
                  "odds",o,"pair",a,2*a,flush=True)
            with Solver(name="cadical195",bootstrap_with=clauses) as solver:
                rounds = 0
                while solver.solve():
                    model = set(solver.get_model())
                    A = {r for r in range(q) if r+1 in model}
                    assert len(A)==k
                    bad = {tuple(sorted(e)) for t in cwr(sorted(A),3)
                           if (e:=cube(q,*t)) <= A}
                    if not bad:
                        assert interval_witness(A,q,m) is None
                        print("COUNTEREXAMPLE",q,sorted(A),"contained triples 0",flush=True)
                        return
                    for e in sorted(bad):
                        solver.add_clause([-(r+1) for r in e])
                    rounds += 1
                print("UNSAT","arcs" if arcs else "unrestricted",o,a,
                      "separation rounds",rounds,"conflicts",solver.accum_stats()["conflicts"],
                      "seconds",round(monotonic()-start,2),flush=True)

if __name__=="__main__":
    p=get_context("fork").Process(target=main)
    p.start()
    p.join(280)
    if p.is_alive():
        p.terminate()
        p.join()
        print("TIME LIMIT: unfinished branches unknown",flush=True)
    elif p.exitcode:
        print("worker exit",p.exitcode,flush=True)
```
