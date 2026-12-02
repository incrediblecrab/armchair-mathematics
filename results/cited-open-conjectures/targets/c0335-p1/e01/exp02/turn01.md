```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import floor, ulp

# Intern rooted trees by their unordered lists of child types.
types, lookup, mult, size = [], {}, [], []
def node(children=()):
    c = tuple(sorted(children))
    if c not in lookup:
        i = lookup[c] = len(types)
        types.append(c)
        mult.append(tuple(Counter(c).items()))
        size.append(1 + sum(size[j] for j in c))
    return lookup[c]
leaf = node()

def unrooted(t):
    n = size[t]
    while types[t]:
        u = max(types[t], key=size.__getitem__)
        if 2*size[u] < n:
            break
        c = list(types[t])
        c.remove(u)
        other = node(c)
        if 2*size[u] == n:
            return ("edge", *sorted((u, other)))
        t = node((*types[u], other))
    return ("vertex", t)

# F(z) = min_{sum x=1} x'(zI-D)x. For an edge with descendant
# mass t, its contribution to -x'Dx is 2t^2-2t.
# A subtree's minimized energy, including its incoming edge, is
# (t-u)^2/g + v. Only the root has no incoming edge.
def evaluator(z):
    iz = 1/z
    @cache
    def aggregate(t):
        s, p, q = iz, 0, 0
        for child, count in mult[t]:
            g, u, v = message(child)
            s += count*g
            p += count*u
            q += count*v
        return s, p, q
    def message(t):
        s, p, q = aggregate(t)
        den = 1 + 2*s
        return s/den, (p+s)/den, q+(2*p*p-2*p-s)/den
    def F(t):
        s, p, q = aggregate(t)
        return (1-p)**2/s + q
    return F

def family(b, h, m):
    @cache
    def parts(d, a):
        w = b**(h-d-1)
        return tuple(min(w, max(0, a-i*w)) for i in range(b+(d == 0)))
    @cache
    def base(d, a):
        if d == h:
            return node([leaf]*(b*a))
        return node(base(d+1, v) for v in parts(d, a))
    def path(i):
        return tuple((i//b**j) % (b+1 if j == h-1 else b)
                     for j in reversed(range(h)))
    def change(P, edit, d=0, a=m):
        if not P:
            return edit(base(d, a))
        i = P[0]
        if d == h:
            assert a == 1
            c = [leaf]*b
            assert len(P) == 1
            c[i] = edit(leaf)
        else:
            pp = parts(d, a)
            c = [base(d+1, v) for v in pp]
            c[i] = change(P[1:], edit, d+1, pp[i])
        return node(c)
    def deep_reps(d, a, P=()):
        if d == h:
            yield P+(0,)
        else:
            seen = set()
            for i, v in enumerate(parts(d, a)):
                if v and v not in seen:
                    seen.add(v)
                    yield from deep_reps(d+1, v, P+(i,))
    extend = lambda t: node((*types[t], leaf))
    insert = lambda t: node([t])
    def remove_at(P):
        idx = P[-1]
        # All children at each of these deletion parents are leaves.
        def remove(t):
            assert all(u == leaf for u in types[t]) and idx < len(types[t])
            return node(types[t][1:])
        return change(P[:-1], remove)
    ca = change(path(m), extend)
    cd = remove_at(path(m-1)+(b-1,))
    alternatives = {"add": {}, "sub": {}, "del": {}}
    for P in deep_reps(0, m):
        alternatives["add"].setdefault(change(P, extend), P)
        for j in range(1, h+1):
            alternatives["sub"].setdefault(change(P[:j], insert), P[:j])
    shallow = path((b+1)*b**(h-1)-1)
    alternatives["del"][remove_at(shallow)] = shallow
    return ca, cd, alternatives

def bracket(t, h):
    n = size[t]
    lo, hi = 0., float(n*(2*h+4))
    for _ in range(58):
        x = (lo+hi)/2
        if evaluator(x)(t) > 0:
            hi = x
        else:
            lo = x
    den = 1 << 30
    a = floor(hi*den)
    step = max(2, int(8*ulp(hi)*den))
    while True:
        l, r = Q(a-step, den), Q(a+step, den)
        fl, fr = evaluator(l), evaluator(r)
        if fl(t) < 0 < fr(t):
            return l, r, fl, fr
        step *= 2

def run(grid):
    counts = Counter()
    maxn = 0
    sample = {}
    for b, h in grid:
        k = b**(h-1)
        for off in (-1, 0, 1):
            m = k+off
            ca, cd, alts = family(b, h, m)
            for C, ops in ((ca, ("add","sub")), (cd, ("del",))):
                maxn = max(maxn, size[C])
                l, r, fl, fr = bracket(C, h)
                uc = unrooted(C)
                for op in ops:
                    for T, P in alts[op].items():
                        assert size[C] == size[T]
                        if unrooted(T) == uc:
                            verdict = "isomorphic"
                        elif fr(T) < 0:
                            verdict = "C<T"
                        elif fl(T) > 0:
                            verdict = "T<C"
                            print("COUNTEREXAMPLE:", b,h,m,op,P,size[T],
                                  "z",l,"F_T",fl(T),"F_C",fl(C), flush=True)
                        else:
                            verdict = "unresolved"
                            print("REFINE:", b,h,m,op,P,l,r, flush=True)
                        counts[off,op,verdict] += 1
                        if b == h == 2 and verdict == "C<T":
                            sample.setdefault((off,op), (P,size[C],r))
    print("Maximum order:", maxn)
    print("Counts (m-k, operation, exact comparison):")
    for item in sorted(counts.items()):
        print(*item)
    print("Small examples (T site is a zero-based child path; rho(C)<z<rho(T)):")
    for key, value in sorted(sample.items()):
        print(key, value)

run([(b,h) for b in (2,3,4,5,8,16) for h in range(2,7)])
```
