```python
from itertools import combinations, combinations_with_replacement
from fractions import Fraction as Q
from functools import lru_cache
from time import monotonic
from scipy.optimize import linprog

# Test the five-exceptional-row family at EVERY dyadic row length.
# Relax the interval restriction: allow the partial rows to be arbitrary.
# Search for exact rational upper bounds on the sum of their densities.
#
# For fixed low generators, choose their high coordinates independently
# and uniformly. Condition on prescribed values of some subset sums J.
# If J together with position k is independent mod 2, the high coordinate
# at k remains uniform: an odd minor is invertible modulo every 2^h.
# Thus if all dependent unconditioned positions are full, avoiding a cube
# requires the sum of the remaining miss probabilities to be at least one.

def ind(J):
    span = {0}
    for v in J:
        if v in span:
            return False
        span |= {s ^ v for s in span}
    return True

@lru_cache(None)
def remainders(M):
    M = tuple(M)
    rem = set()
    for j in range(min(3,len(M))+1):
        for J in combinations(M,j):
            K = frozenset(v for v in M if v not in J)
            if ind(J) and all(ind(J+(v,)) for v in K):
                rem.add(K)
    return tuple(tuple(sorted(K)) for K in rem if not any(T<K for T in rem))

@lru_cache(maxsize=16384)
def bound(p, inequalities):
    if not p:
        return Q(0)
    C = [a for a,b in inequalities]
    d = [b for a,b in inequalities]
    sol = linprog([-1]*p,A_ub=C,b_ub=d,bounds=(0,None),method="highs")
    assert sol.success
    # The floating solver only proposes a dual. Verify the bound using
    # rational arithmetic, adding missing coverage via alpha_i <= 1.
    dual = [(a,b,max(Q(0),Q(float(-v)).limit_denominator(100000)))
            for (a,b),v in zip(inequalities,sol.ineqlin.marginals) if v<0]
    upper = sum((b*w for a,b,w in dual),Q(0))
    upper += sum(max(Q(0),1-sum(w*a[i] for a,b,w in dual)) for i in range(p))
    return upper

def search(B,cap,seconds):
    start = monotonic()
    ALL = (1<<B)-1
    odd = sum(1<<r for r in range(1,B,2))
    goal = 5*B//8
    units = []
    for u in range(1,B,2):
        t = [0]*(1<<B)
        for k in range(1,1<<B):
            e = k & -k
            t[k] = t[k-e] | (1 << (((e.bit_length()-1)*u)%B))
        units.append(t)

    cubes = []
    for a,b,c in combinations_with_replacement(range(B),3):
        v = (0,a,b,(a+b)%B,c,(a+c)%B,(b+c)%B,(a+b+c)%B)
        cube = sum(1<<i for i in set(v[1:]))
        cubes.append((v,cube))

    # Additional valid inequalities from repeated generators.
    base = []
    for r in range(B):
        # x and 3x are uniform in their respective rows. The probability
        # of 2x lying in A is at least 2*alpha[2r]-1.
        base.append(((r,(3*r)%B,(2*r)%B,(2*r)%B),3))
    for r in range(B//2):
        s = r+B//2
        # Together, the two double images sample opposite half-rows.
        base.append(((r,s,(3*r)%B,(3*s)%B,(2*r)%B,(2*r)%B),4))

    passed = [0]*(cap+1)
    left = [0]*(cap+1)
    example = {}
    finished = True
    for F in range(0,ALL+1,2):  # row zero cannot be full
        if monotonic()-start > seconds:
            finished = False
            break
        f = F.bit_count()
        if f+cap <= goal or 3*(F&odd).bit_count() >= B:
            continue
        if any(t[F]<F for t in units) or any(not (cube & ~F) for _,cube in cubes):
            continue
        stabilizer = [t for t in units if t[F]==F]
        forbidden = set()
        info = []
        for v,cube in cubes:
            need = cube & ~F
            if need.bit_count()>cap:
                continue
            M = tuple(j for j in range(1,8) if not (F>>v[j])&1)
            rem = remainders(M)
            if () in rem:
                forbidden.add(need)
            else:
                info.append((need,v,rem))
        allowed = ALL ^ F
        for e in forbidden:
            if e.bit_count()==1:
                allowed &= ~e
        Arows = [r for r in range(B) if (allowed>>r)&1]
        if f+min(cap,len(Arows))<=goal:
            continue
        nogood = sorted((e for e in forbidden if not (e & ~allowed)),
                        key=int.bit_count)
        for p in range(max(0,goal+1-f),min(cap,len(Arows))+1):
            for Prows in combinations(Arows,p):
                P = sum(1<<r for r in Prows)
                if any(t[P]<P for t in stabilizer) or any(not (e & ~P) for e in nogood):
                    continue
                passed[p] += 1
                S = F|P
                index = {r:i for i,r in enumerate(Prows)}
                rhs = {}
                def add(rows,b):
                    a = [0]*p
                    for r in rows:
                        if (F>>r)&1:
                            b -= 1
                        elif r in index:
                            a[index[r]] += 1
                    a = tuple(a)
                    rhs[a] = min(rhs.get(a,b),b)
                for r in Prows:
                    add((r,),1)
                # Proposition 2: a strict improvement has fewer than B/3
                # odd rows' worth of points. Relax '<' to '<='.
                add(tuple(range(1,B,2))*3,B)
                for rows,b in base:
                    add(rows,b)
                for need,v,rem in info:
                    if not (need & ~P):
                        for K in rem:
                            add(tuple(v[j] for j in K),len(K)-1)

                # If two of y,y+x,y+2x have full rows and the third has
                # a present row, every x in row r admits such a progression.
                # Therefore x and 2x cannot both be selected in those circumstances.
                separated = set()
                for r in range(B):
                    if not (S>>r)&1:
                        separated.add(r)
                        continue
                    for y in range(B):
                        triple = (y,(y+r)%B,(y+2*r)%B)
                        if all((S>>i)&1 for i in triple) and sum((F>>i)&1 for i in triple)>=2:
                            separated.add(r)
                            add((r,(2*r)%B,(2*r)%B),2)
                            break
                    if (F>>((2*r)%B))&1:
                        # Some selected x has selected double; translates
                        # of each high row cannot contain a whole progression.
                        for y in range(B):
                            add((y,(y+r)%B,(y+2*r)%B),2)
                for r in range(B//2):
                    s = r+B//2
                    if r in separated and s in separated:
                        add((r,s,(2*r)%B,(2*r)%B),2)

                if min(rhs.values())<0:
                    continue
                # A nonempty partial row has strictly positive density.
                if any(b==0 and any(a) for a,b in rhs.items()):
                    continue
                ineq = tuple(sorted((a,b) for a,b in rhs.items() if any(a)))
                U = f + bound(p,ineq)
                if U>goal:
                    left[p] += 1
                    if p not in example or U>example[p][0]:
                        example[p] = (U,tuple(r for r in range(B) if F>>r&1),Prows)

    print("B",B,"complete",finished,"partial cap",cap,
          "target normalized mass >",goal,flush=True)
    for p in range(cap+1):
        print(" partial rows",p,"symmetry reps past rank exclusions",passed[p],
              "not excluded by rational bounds",left[p],
              "largest unresolved (upper bound, full rows, partial rows)",
              example.get(p),flush=True)

search(8,8,50)
search(16,5,220)
```
