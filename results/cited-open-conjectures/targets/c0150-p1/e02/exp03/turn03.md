```python
from functools import cache
from itertools import combinations
from math import comb, factorial
from fractions import Fraction

def cores(h):
    skeletons = [[(i, i+1) for i in range(h-1)]]
    for arms in {4: [(1,1,1)], 5: [(1,1,2)], 6: [(1,1,3), (1,2,2)]}[h]:
        edges, w = [], 1
        for arm in arms:
            v = 0
            for _ in range(arm):
                edges.append((v,w))
                v, w = w, w+1
        skeletons.append(edges)
    if h == 6:
        skeletons.append([(0,1),(0,2),(0,3),(1,4),(1,5)])
    for sk in skeletons:
        edges, w = list(sk), h
        for v in range(h):
            for _ in range(3-sum(v in e for e in sk)):
                edges.append((v,w))
                w += 1
        yield tuple(sorted(tuple(sorted(e)) for e in edges))

def reps_for(h, cc):
    reps = {}
    for ci,E in enumerate(cc):
        g = [[] for _ in range(len(E)+1)]
        for i,(u,v) in enumerate(E):
            g[u].append((v,i))
            g[v].append((u,i))
        for I in combinations(range(len(E)),3):
            def enc(v,p):
                return tuple(sorted((i in I,enc(w,v)) for w,i in g[v] if w != p))
            reps.setdefault(min(enc(v,-1) for v in range(h)), (ci,I))
    return reps

def expanded_dag(reps,L):
    children = []
    @cache
    def intern(key):
        children.append(key)
        return len(children)-1
    @cache
    def build(key):
        kids = []
        for long,sub in key:
            v = build(sub)
            for _ in range(L-1+long):
                v = intern((v,))
            kids.append(v)
        return intern(tuple(sorted(kids)))
    return children, [build(k) for k in reps]

def exact_jets(children,roots,n,D):
    # H(t)=D_n(1+t)F(1+t) = [n]!_(1+t) * (-t)^n F(1+t).
    # In its forest expansion a summand is t^s times
    # [n]! / prod_C [|C|], a q-multinomial times prod_C [|C|-1]!.
    # The latter polynomial is nonnegative, degree <= n(n-1)/2,
    # and has coefficient sum <= n!. Hence the first D+1 integer
    # Taylor coefficients of H are nonnegative and each < base=2^b.
    E = n*(n-1)//2
    b = ((1 << (n-1))*factorial(n)*comb(E,D)).bit_length()
    bits = b*(D+1)
    full = (1 << bits)-1
    shifts, masks, inv = [0], [full], [0]
    bracket, fact = 0,1
    for k in range(1,n+1):
        bracket = 1 + bracket + (bracket << b)  # [k]_(1+2^b)
        fact = (fact*(bracket & full)) & full
        v2 = (k & -k).bit_length()-1
        assert (bracket & -bracket) == 1 << v2
        shift = b*(k-1)-v2
        if shift < bits:
            m = 1 << (bits-shift)
            shifts.append(shift)
            masks.append(m-1)
            inv.append(pow((bracket >> v2) & (m-1),-1,m))
    cap = len(inv)-1

    uses = [0]*len(children)
    for kids in children:
        for v in kids:
            uses[v] += 1
    rows, totals = [None]*len(children), []
    for v,kids in enumerate(children):
        A = [0,1]
        for j,u in enumerate(kids):
            B, f = rows[u], totals[u]
            if j == 0:
                A = [0,f] + [B[i] & masks[i+1] for i in range(1,min(cap,len(B)))]
            else:
                size = min(cap+1,len(A)+len(B)-1)
                C = [0]*size
                for i in range(1,len(A)):
                    x = A[i]
                    C[i] += x*(f & masks[i])
                    for j2 in range(1,min(len(B),size-i)):
                        m = masks[i+j2]
                        C[i+j2] += (x & m)*(B[j2] & m)
                A = [c & masks[i] for i,c in enumerate(C)]
            uses[u] -= 1
            if not uses[u]:
                rows[u] = None
        # The normalized weight of a closed k-component is
        # (2^b)^(k-1)/[k]_(1+2^b) = 2^shifts[k] * inv[k] modulo 2^bits.
        total = A[1]
        for k in range(2,len(A)):
            total += ((A[k]*inv[k]) & masks[k]) << shifts[k]
        totals.append(total & full)
        if uses[v]:
            rows[v] = A
    return b, [(fact*totals[v]) & full for v in roots]

last_digit = {4:(11,17,23), 5:(12,18,24), 6:(14,22,30)}
for h in (4,5,6):
    cc = list(cores(h))
    reps = reps_for(h,cc)
    params = list(reps.values())
    internal = [sum(max(cc[ci][j]) < h for j in I) for ci,I in params]
    for L,D in zip((3,5,7),last_digit[h]):
        n = (2*h+1)*L+4
        children, roots = expanded_dag(reps,L)
        b,vals = exact_jets(children,roots,n,D)
        classes, prev, last_pair = [],1,None
        for d in range(D+1):
            mask = (1 << (b*(d+1)))-1
            seen = {}
            pair = None
            for i,z in enumerate(vals):
                x = z & mask
                if x in seen:
                    pair = (seen[x],i)
                else:
                    seen[x] = i
            if len(seen) != prev:
                classes.append((d,len(seen)))
                prev = len(seen)
            if pair is None:
                break
            last_pair = pair
        print("h,L,n; EXACT (Taylor degree,cumulative classes):",
              (h,L,n),classes,flush=True)
        a = classes[0][0]
        digit_mask = (1 << b)-1
        first = [(z >> (a*b)) & digit_mask for z in vals]
        relation = set(zip(internal,first))
        ordered = sorted(relation)
        print("first split exactly by #long internal edges:",
              len(relation)==len(set(internal))==len(set(first)),
              "first normalized Taylor differences vs internal=0:",
              [(k,str(Fraction(c-ordered[0][1],factorial(n)))) for k,c in ordered],
              flush=True)
        if prev == len(roots) and last_pair:
            i,j = last_pair
            d = classes[-1][0]
            ca,cb = [(vals[r] >> (d*b)) & digit_mask for r in (i,j)]
            print("deep pair; first normalized difference (first minus second):",
                  params[i],params[j],d,str(Fraction(ca-cb,factorial(n))),flush=True)
```
