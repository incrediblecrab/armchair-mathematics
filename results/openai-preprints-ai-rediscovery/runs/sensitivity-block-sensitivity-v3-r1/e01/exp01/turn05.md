```python
from math import isqrt, comb
from threading import Timer
from time import monotonic
from pysat.solvers import Minisat22

# Try to exclude b=6,...,9 in all dimensions. Since L<sqrt(b)<=3,
# every inclusion-minimal witness has size at most 2 and at most two
# witnesses are singletons. Work on the union of selected witnesses.
# Further discard vertices of weight >w; UNSAT on the resulting
# induced graph is already conclusive, but SAT need not extend.
deadline = monotonic() + 260

def probe(b, a, q, w, seconds):
    n = a + 2*q
    k = isqrt(b-1)
    vertices = [x for x in range(1 << n) if x.bit_count() <= w]
    idx = {x:i+1 for i,x in enumerate(vertices)}
    N = len(vertices)
    last = N
    fixed = {0:0}
    for i in range(a):
        fixed[1 << i] = 1
    for j in range(q):
        i = a+2*j
        fixed[1 << i] = fixed[2 << i] = 0
        fixed[3 << i] = 1

    with Minisat22() as sat:
        add = sat.add_clause
        for x,y in fixed.items():
            add([idx[x] if y else -idx[x]])

        # Forward unary totalizer: entry h-1 is forced if >=h literals
        # are true. Setting each entry to that exact predicate suffices.
        def levels(v, cap):
            nonlocal last
            if len(v) <= 1:
                return v
            mid = len(v)//2
            A, B = levels(v[:mid], cap), levels(v[mid:], cap)
            d = min(cap, len(A)+len(B))
            out = list(range(last+1,last+d+1))
            last += d
            for side in (A,B):
                for i,u in enumerate(side):
                    add([-u,out[i]])
            for i,u in enumerate(A,1):
                for j,vv in enumerate(B[:cap-i],1):
                    add([-u,-vv,out[i+j-1]])
            return out

        flags = [{},{}]
        for y in (0,1):
            for p in range(k+1):
                for m in range(1,b):
                    # An edge with bit unequal to the output has this
                    # property at BOTH endpoints, forcing 1/sqrt(b)<t<sqrt(b).
                    if (b-m)**2 > b*p*p:
                        last += 1
                        flags[y][p,m] = last
        for (p,m),u in flags[0].items():
            for (r,h),v in flags[1].items():
                d = b+p*r-m*h
                if d <= 0 or d*d <= b*(p+r)**2:
                    add([-u,-v])

        for x in vertices:
            if x % 128 == 0 and monotonic() >= deadline:
                return "TIME"
            adj = [(i,idx[z]) for i in range(n) if (z:=x^(1<<i)) in idx]
            for y in ([fixed[x]] if x in fixed else (0,1)):
                sign = 1 if y == 0 else -1
                guard = [sign*idx[x]]
                P, M = [], []
                for i,v in adj:
                    (P if (x >> i)&1 == y else M).append(sign*v)
                P, M = levels(P,k+1), levels(M,b)
                if len(P) > k:
                    add(guard+[-P[k]])
                for p in range(min(k,len(P))+1):
                    head = guard + ([-P[p-1]] if p else [])
                    for m,v in enumerate(M,1):
                        u = flags[y].get((p,m))
                        add(head+[-v]+([u] if u else []))
                        if u is None:
                            break

        remaining = min(seconds,deadline-monotonic())
        if remaining <= 0:
            return "TIME"
        timer = Timer(remaining,sat.interrupt)
        timer.start()
        try:
            ans = sat.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        if ans and w == n and a+q == b:
            model = sat.get_model()
            vals = {x:int(model[idx[x]-1]>0) for x in vertices}
            assert all(vals[x]==y for x,y in fixed.items())
            rows = [set(),set()]
            for x,y in vals.items():
                D = [i for i in range(n) if vals[x^(1<<i)]!=y]
                p = sum((x>>i)&1 == y for i in D)
                rows[y].add((p,len(D)-p))
            assert all(p*p < b for R in rows for p,m in R)
            for p,m in rows[0]:
                for r,h in rows[1]:
                    d = b+p*r-m*h
                    assert d>0 and d*d>b*(p+r)**2
            print("FULL SEED", b,a,q,hex(sum(vals[x]<<x for x in vertices)),rows,flush=True)
        return {False:"UNSAT",True:"SAT",None:"LIMIT"}[ans]

for b in range(6,10):
    targets = {(a,b-a) for a in range(3)}
    # An obstruction on a subpacking covers every target containing it.
    for a,q in [(0,b-2),(2,b-2),(1,b-1),(0,b)]:
        covers = {(aa,qq) for aa,qq in targets if aa>=a and qq>=q}
        if not covers or monotonic()>=deadline:
            continue
        n = a+2*q
        for w in dict.fromkeys([3,4,5,n] if n<=13 else [3,4,5,6]):
            if sum(comb(n,i) for i in range(w+1))>9000 or monotonic()>=deadline:
                continue
            ans = probe(b,a,q,w,3 if a+q<b else (5 if w<n else 12))
            print("b",b,"core",(a,q),"radius",w,ans,flush=True)
            if ans=="UNSAT":
                targets -= covers
                break
    print("b",b,"unexcluded (singletons,pairs):",sorted(targets),flush=True)
```
