```python
from itertools import combinations_with_replacement
from collections import Counter
from math import comb, factorial, gcd, lcm, prod

# Start one term below the required length, but with EVERY term already
# in one fiber. Determine all strict Davenport constructions obtainable
# by appending terms anywhere in H, not just in the displayed fiber.
# Core: (n-1) copies each of (e_i,1) and (u-e_i,1), u=e_1.
for n in (3, 4, 5):
    r, m = 2*n+1, 2*n-1
    M, L = n*m, 2*n*m-1
    B = L-1
    u = (1,) + (0,)*(r-1)
    assert 2*r*(n-1) == B

    def lift_costs(d):
        # d is the vector of least nonnegative difference residues.
        # Each nonzero d_i can be lifted either to d_i or to d_i-n.
        # Return minimum total absolute cost by parity of #negative lifts.
        cost = sum(min(v,n-v) for v in d)
        parity = sum(2*v>n for v in d) % 2
        flip = min((abs(n-2*v) for v in d if v), default=B+1)
        return (cost,cost+flip) if parity==0 else (cost+flip,cost)

    holes = Counter()
    examples = {}
    covered = 0
    for d in combinations_with_replacement(range(n),r):
        sd = sum(d)
        costs = lift_costs(d)
        ways = factorial(r)//prod(factorial(k) for k in Counter(d).values())
        for t in range(M):
            # For target x=d+j*u at length k, j is the total number of
            # second-type terms mod n. Since sigma(u)=1, necessarily
            # j=k-sigma(x) mod n, and therefore 2j=t-sigma(d) mod n.
            # Thus (d,j) enumerates every x exactly once, before row
            # permutation compression. This also applies to composite n.
            for j in range(n):
                if (2*j-t+sd)%n:
                    continue
                represented = False
                for k in range(t,B+1,M):
                    # If f lifts are negative, sum of lifted differences
                    # is sd-n*f. We need (k-sd+n*f)/2 == j mod n.
                    parity = ((sd+2*j-k)//n)%2
                    if costs[parity] <= min(k,B-k):
                        represented = True
                        break
                if represented:
                    covered += ways
                else:
                    holes[t] += ways
                    x = tuple((v+j*w)%n for v,w in zip(d,u))
                    # Prefer an extension with full order and mod-m tag 1:
                    # then the coprime cyclic factor cannot explain the miss.
                    z = (-t)%M
                    ord_a = lcm(M//gcd(M,z),*(n//gcd(n,v) for v in x))
                    score = (ord_a==M, z%m==1, z)
                    if score > examples.get("score",(-1,-1,-1)):
                        examples = dict(score=score,x=x,t=t,z=z,order=ord_a)
    assert covered + sum(holes.values()) == M*n**r

    def indexed(x,t):
        # Independent coefficient computation: weight each axis choice by
        # both binomial factors and track its length and #second terms mod n.
        ans = 0
        for j in range(n):
            dp = {(0,0):1}
            for xi,ui in zip(x,u):
                q = Counter()
                for b in range(n):
                    a = (xi-j*ui+b)%n
                    mult = comb(n-1,a)*comb(n-1,b)
                    for (k,y),count in dp.items():
                        q[k+a+b,(y+b)%n] += mult*count
                dp = q
            ans += sum(dp.get((k,j),0) for k in range(t,B+1,M))
        return ans

    assert indexed((0,)*r,0)==1
    print("n,M,L",n,M,L,"core length",B,"indexed nonempty H-zero sums",0)
    print("missing H-sums by cyclic residue (exact cardinalities):",sorted(holes.items()))
    if not holes:
        print("core is unextendible even outside the fiber")
        continue
    x,t,z = examples["x"],examples["t"],examples["z"]
    a = tuple((-v)%n for v in x)
    extra_count = indexed(x,t)
    assert extra_count==0
    # A homomorphism taking ALL core terms to 1 must be the displayed
    # cyclic projection: if beta=pi(0,1), pi(e_i,0)=1-beta for every i;
    # the term (u-e_1,1)=(0,1) itself forces beta=1.
    whole = int(z==1)
    candidate = B+whole
    print("append (a,z) =", (a,z), "order",examples["order"],
          "strict length",L,"indexed nonempty H-zero sums",extra_count,
          "exact maximum fiber",candidate)
    print("number of one-term extensions attaining the entire fiber:",holes[M-1])
    overlap = set(holes) & {(v+w)%M for v in holes for w in holes}
    print("possible residue of sum of two holes that is also a hole:",sorted(overlap))
```
