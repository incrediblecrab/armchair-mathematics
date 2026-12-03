```python
from math import comb
from time import monotonic

# Audit the compressed trace predicate against literal intersections on [10].
def realizes(m, p, e, a, b, i, j, l):
    c = m-a-b
    return (p >= i and e >= j and
            max(0, p-i-l) + max(0, e-j-b+l) <= c)

def audit(m):
    pair = [3 << (2*h) for h in range(m)]
    orbits = {}
    for A in range(1 << (2*m)):
        orbit = (sum((A & q) == q for q in pair), sum(not (A & q) for q in pair))
        orbits.setdefault(orbit, []).append(A)
    checks = 0
    for a in range(m+1):
        for b in range(m-a+1):
            S = sum(pair[:a]) + sum(1 << (2*h) for h in range(a, a+b))
            for (p,e), orbit in orbits.items():
                traces = {A & S for A in orbit}
                T = S
                while True:
                    i = sum((T & q) == q for q in pair[:a])
                    j = sum(not (T & q) for q in pair[:a])
                    l = (T >> (2*a)).bit_count()
                    assert realizes(m,p,e,a,b,i,j,l) == (T in traces)
                    checks += 1
                    if not T:
                        break
                    T = (T-1) & S
    return checks

print("literal trace checks", audit(5), flush=True)
start = monotonic()
deadline = start + 255

def solve(m,d):
    assert d < m
    t = m-d
    bound = comb(2*m,d)
    # x=e-t. Inclusion-incomparable orbits form a strictly increasing (p,x) chain.
    cells = [(p,x) for p in range(d+1) for x in range(d-p+1)]
    weights = [comb(m,d-x)*comb(d-x,p)*(1 << (d-x-p)) for p,x in cells]
    assert sum(w for (p,x),w in zip(cells,weights) if p == x) == bound
    bits = [1 << h for h in range(len(cells))]
    universe = (1 << len(cells))-1
    types = range((d+1)//2+1)
    allowed = universe
    for h,(p,x) in enumerate(cells):
        e = t+x
        # A single orbit shatters a probe iff it meets every trace constraint.
        if any(a <= min(p,e) and max(p,e) <= t+a-1 and p+x <= d-a
               for a in types):
            allowed ^= bits[h]
    def upper(mask):
        # dp[x+1] is the maximum chain weight in a prefix rectangle.
        dp = [0]*(d+2)
        paths = [0]*(d+2)
        h = 0
        for p in range(d+1):
            diag = diagpath = 0
            for y in range(1,d-p+2):
                old, oldpath = dp[y], paths[y]
                if dp[y-1] > old:
                    dp[y], paths[y] = dp[y-1], paths[y-1]
                if mask & bits[h] and diag+weights[h] > dp[y]:
                    dp[y], paths[y] = diag+weights[h], diagpath | bits[h]
                diag, diagpath = old, oldpath
                h += 1
            # The triangular boundary shrinks. Earlier, wider rows can still win.
        y = max(range(d+2), key=dp.__getitem__)
        return dp[y], paths[y]

    root, rootpath = upper(allowed)
    if root <= bound:
        assert root == bound
        return 0,1,None

    def threshold(f, values):
        return {v:sum(bit for (p,x),bit in zip(cells,bits) if f(p,x,v)) & allowed
                for v in values}
    vals = range(-m-1,2*m+2)
    plo = threshold(lambda p,x,v:p>=v, range(d+2))
    phi = threshold(lambda p,x,v:p<=v, vals)
    elo = threshold(lambda p,x,v:t+x>=v, range(d+2))
    ehi = threshold(lambda p,x,v:t+x<=v, vals)
    shi = threshold(lambda p,x,v:p+x<=v, range(d+1))

    def minimal(masks):
        out = []
        for v in sorted(set(masks),key=int.bit_count):
            if not any((u & v) == u for u in out):
                out.append(v)
        return out

    holes = []
    for a in types:
        b = d+1-2*a
        c = m-a-b
        masks = (plo[i] & elo[j] & phi[c+i+l] & ehi[c+j+b-l] & shi[d-a+i+j]
                 for i in range(a+1) for j in range(a-i+1) for l in range(b+1))
        hs = minimal(masks)
        if hs != [0]:
            holes.append(hs)
    holes.sort(key=len)
    seen = set()
    stop = min(deadline, monotonic()+6)
    def search(mask, value, path):
        if value <= bound or mask in seen:
            return None
        seen.add(mask)
        if len(seen)%64 == 0 and monotonic() > stop:
            raise TimeoutError
        best = None
        for hs in holes:
            if all(h & path for h in hs):
                children = minimal(mask & h for h in hs)
                if best is None or len(children) < len(best):
                    best = children
                    if len(best) == 1:
                        break
        if best is None:
            profiles = [(p,t+x) for h,(p,x) in enumerate(cells) if path & bits[h]]
            cert = []
            for a in types:
                b = d+1-2*a
                hole = next((i,j,l) for i in range(a+1) for j in range(a-i+1)
                            for l in range(b+1) if not any(
                                realizes(m,p,e,a,b,i,j,l) for p,e in profiles))
                cert.append((a,b,*hole))
            return dict(m=m,d=d,profiles=profiles,size=value,bound=bound,holes=cert)
        for rem in best:
            child = mask ^ rem
            if child in seen:
                continue
            v,q = upper(child)
            ans = search(child,v,q)
            if ans is not None:
                return ans
        return None
    try:
        witness = search(allowed,root,rootpath)
    except TimeoutError:
        return root-bound,len(seen),"timeout"
    return root-bound,len(seen),witness

def experiment():
    seed = solve(15,7)
    print("seed (relaxed excess, nodes above threshold or root, witness)",seed,flush=True)
    if isinstance(seed[2],dict):
        return
    for d in range(4,36):
        done, skipped, branches = [], [], 0
        peak = (0,None)
        for m in sorted(set(range(d+1,3*d+1)) | {4*d,6*d,10*d}):
            if monotonic() >= deadline:
                print("partial d", d, "proved m", done, "timeouts", skipped, flush=True)
                return
            excess,nodes,result = solve(m,d)
            if isinstance(result,dict):
                print("WIN",result,flush=True)
                return
            if result == "timeout":
                skipped.append(m)
            else:
                done.append(m)
            branches += nodes
            if excess > peak[0]:
                peak = excess,m
        print("d",d,"cases proved",len(done),"timeouts",skipped,
              "max relaxed excess and m",peak,"nodes",branches,flush=True)

experiment()
```
