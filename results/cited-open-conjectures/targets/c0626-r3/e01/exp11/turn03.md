```python
from itertools import product
from functools import reduce
from operator import xor

# An actual q-term zero sum also suffices. Indeed D(G + C_q)=4q-2
# (direct sum, by the p-group formula). Tag each term with 1 in C_q:
# any 4q-2 terms then contain a zero sum of length q, 2q, or 3q.
# Given a q-zero, apply this first to 4q-2 remaining terms. Only another
# q-zero does not immediately finish; then exactly 4q-2 terms remain,
# and all three outcomes finish using zero, one, or two saved q-zeros.

def run(Q):
    K = 3*Q
    ALL = (1 << (Q*(K+1))) - 1
    ONES = ALL // ((1<<Q)-1)
    LOW = [ONES*((1<<(Q-z))-1) for z in range(Q)]

    def shift(v,d,z):
        return ((((v & LOW[z]) << z) |
                 ((v & (ALL ^ LOW[z])) >> (Q-z))) << (Q*d)) & ALL

    def pairs(v):
        while v:
            b = v & -v
            yield divmod(b.bit_length()-1,Q)
            v ^= b

    def conv(a,b):
        if a.bit_count() < b.bit_count():
            a,b = b,a
        out = 0
        for d,z in pairs(b):
            out |= shift(a,d,z)
        return out

    def minimal(reps):
        keep = {}
        for v in sorted(reps,key=int.bit_count):
            if not any((w & v) == w for w in keep):
                keep[v] = reps[v]
        return keep

    M = (2*Q)//3
    def packets(m):
        subsets = []
        for mask in range(1<<m):
            I = tuple(i for i in range(m) if mask>>i & 1)
            if reduce(xor,(i+1 for i in I),0) == 0:
                subsets.append(I)
        reps = {}
        for a in product(range(4),repeat=m):
            v = 0
            for I in subsets:
                v |= 1 << (Q*len(I)+sum(a[i] for i in I)%Q)
            reps.setdefault(v,a)
        reps = minimal(reps)
        cur = {v:1 for v in reps}
        levels = [{1:None}]
        for _ in range(M):
            cur = {v:conv(w,v) for v,w in cur.items()}
            levels.append(minimal({w:reps[v] for v,w in cur.items()}))
        return levels

    def tails(n):
        reps = {}
        for a in range(n+1):
            for b in range(n-a+1):
                for c in range(n-a-b+1):
                    t = (a,b,c,n-a-b-c)
                    w = 1
                    for z,m in enumerate(t):
                        for _ in range(m):
                            w |= shift(w,1,z)
                    dual = sum(1 << (Q*(K-d)+(-z)%Q) for d,z in pairs(w))
                    reps.setdefault(dual,t)
        return minimal(reps)

    # At dilation L=q/Q take floors of the full, punctured and four tail
    # capacities divided by L. f<=M, f+p>=M-1, f+sum(t)>=2Q-4.
    # A solution in a reduced core lifts by repeating every choice L times.
    F,P = packets(7),packets(6)
    totalbad = 0
    for f in range(M+1):
        p = max(0,M-1-f)
        n = 2*Q-4-f
        T = tails(n)
        C = {conv(x,y):(a,b) for x,a in F[f].items() for y,b in P[p].items()}
        bad3 = badboth = 0
        example = None
        for v,t in T.items():
            short = v >> (2*Q*Q)
            for w,maps in C.items():
                if not (w & v):
                    bad3 += 1
                    if not (w & short):
                        badboth += 1
                        if example is None:
                            example = (maps,t)
        totalbad += badboth
        print("Q,f,p,tail",Q,f,p,n,"profile pairs",len(C)*len(T),
              "missing 3Q",bad3,"missing both Q and 3Q",badboth,
              "first failure",example,flush=True)
    return totalbad

bad = run(8)
if bad:
    print("Refining the dilation grid for q>=32.",flush=True)
    bad = run(16)
print("Universal lifting certificate obtained:",bad == 0)
```
