```python
from collections import Counter
from itertools import combinations
from math import gcd
from time import monotonic
from pysat.solvers import Minisat22

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def mask(it):
    return sum(1 << x for x in it)

def rectangles(P):
    n = len(P)
    cols = [mask(i for i in range(n) if P[i] >> j & 1) for j in range(n)]
    rect = set()
    for R in range(1, 1 << n):
        s = R.bit_count()
        t = n-2-s
        if min(s, t) < 2:
            continue
        ii = tuple(bits(R))
        eligible = [1 << j for j in range(n) if (R & cols[j]).bit_count() <= 2]
        for qq in combinations(eligible, t):
            Q = sum(qq)
            F = 0
            for i in ii:
                z = P[i] & Q
                if z.bit_count() > 2:
                    break
                F |= z << (n*i)
            else:
                if not F:
                    return None
                rect.add(F)
    minimal = set()
    for F in sorted(rect, key=int.bit_count):
        g = (F-1) & F
        while g and g not in minimal:
            g = (g-1) & F
        if not g:
            minimal.add(F)
    return tuple(sorted(minimal))

class Domain:
    def __init__(self, n):
        N = 1 << n
        self.all = (1 << N)-1
        self.on = [mask(c for c in range(N) if c >> j & 1) for j in range(n)]
        self.by_size = [mask(c for c in range(N) if c.bit_count() == z)
                        for z in range(n+1)]
        self.avoid, self.contain = [self.all]*N, [self.all]*N
        for c in range(1, N):
            b = c & -c
            flag = self.on[b.bit_length()-1]
            self.avoid[c] = self.avoid[c ^ b] & ~flag
            self.contain[c] = self.contain[c ^ b] & flag

def planes(xs):
    a = []
    for x in xs:
        k = 0
        while x and k < len(a):
            a[k], x = a[k] ^ x, a[k] & x
            k += 1
        if x:
            a.append(x)
    return a

def at_most(a, t, universe):
    if t < 0:
        return 0
    if t >= (1 << len(a))-1:
        return universe
    ok = universe
    for k, z in enumerate(a):
        if t >> k & 1:
            ok |= ~z
        else:
            ok &= ~z
    return ok & universe

def role_cases(P, fs, dom):
    n = len(P)
    full = (1 << n)-1
    patterns = {i*n+j:set() for i in range(n) for j in bits(P[i])}
    for F in fs:
        ii = [0]*n
        jj = [0]*n
        edges = tuple(bits(F))
        for e in edges:
            i,j = divmod(e,n)
            ii[i] += 1
            jj[j] += 1
        rr = mask(i for i in range(n) if ii[i] == 2)
        cc = mask(j for j in range(n) if jj[j] == 2)
        for e in edges:
            i,j = divmod(e,n)
            patterns[e].add((rr & ~(1 << i), cc & ~(1 << j)))
    for e, v in patterns.items():
        small = []
        for a,b in sorted(v, key=lambda x:x[0].bit_count()+x[1].bit_count()):
            if not any((c & a) == c and (d & b) == d for c,d in small):
                small.append((a,b))
        patterns[e] = [(a,dom.avoid[b]) for a,b in small]

    out = []
    for R in range(1, 1 << n):
        r = R.bit_count()
        # A circulant is invariant under transposing and negating both shores.
        # Also quotient the choice of high rows by simultaneous rotations.
        if 2*r <= n or any((((R << k) & full) | (R >> (n-k))) < R for k in range(1,n)):
            continue
        sizes = range(max(n-r+1, (r+1)//2), r+1)
        valid = sum(dom.by_size[s] for s in sizes)
        from_high = from_low = 0
        for i in range(n):
            if R >> i & 1:
                from_high |= P[i]
            else:
                from_low |= P[i]
                valid &= ~dom.avoid[P[i]]
        valid &= dom.contain[full ^ from_high]
        oneC, twoC = [0]*n, [0]*n
        forcedR, edgecounts = [], []
        for i in bits(R):
            one = two = 0
            for j in bits(P[i]):
                can = 0
                for a, goodC in patterns[n*i+j]:
                    if not a & R:
                        can |= goodC
                # A bad parent edge, if retained, cannot be certified critical.
                z = dom.on[j] & valid & ~can
                valid &= ~(z & (two | twoC[j]))
                two |= one & z
                one |= z
                twoC[j] |= oneC[j] & z
                oneC[j] |= z
            if not valid:
                break
            edgecounts.extend((one,two))
            forcedR.append(two | dom.contain[P[i]])
        if not valid:
            continue
        forcedC = [twoC[j] | (0 if (from_low >> j & 1) else dom.on[j])
                   for j in range(n)]
        nb, nr, nc = map(planes, (edgecounts, forcedR, forcedC))
        for s in sizes:
            p = r+s-n
            # Bad edges are covered by omitted HH edges and matched HH edges.
            # At most 2*s-r high-column incidences can be omitted (r >= s),
            # by balancing all omissions on the two shores.
            z = valid & dom.by_size[s] & at_most(nb, p+2*s-r, dom.all)
            z &= at_most(nr, p, dom.all) & at_most(nc, p, dom.all)
            out.extend((R,C) for C in bits(z))
    return out

def formula(P, fs):
    n = len(P)
    E = [i*n+j for i in range(n) for j in bits(P[i])]
    sv = Minisat22()
    cnt = n*n
    def var():
        nonlocal cnt
        cnt += 1
        return cnt
    def add(c):
        sv.add_clause(list(c))
    m = {e:var() for e in E}
    r, c = [var() for _ in P], [var() for _ in P]
    for i in range(n):
        for star, high in (([e for e in E if e//n == i], r[i]),
                           ([e for e in E if e%n == i], c[i])):
            keep = [e+1 for e in star]
            for a in combinations(keep,3):
                add(a)
            for a in combinations(keep,2):
                add((-high,*a))
            for a in combinations(keep,5):
                add((high,*(-v for v in a)))
            mates = [m[e] for e in star]
            add(mates)
            for a,b in combinations(mates,2):
                add((-a,-b))
    wit = {e:[] for e in E}
    for F in fs:
        ee = tuple(bits(F))
        add(e+1 for e in ee)
        v = var()
        for a,b in combinations(ee,2):
            add((-v,-(a+1),-(b+1)))
        for e in ee:
            wit[e].append(v)
    for e in E:
        i,j = divmod(e,n)
        add((-m[e], e+1))
        add((-m[e], r[i], c[j]))
        add((-(e+1), -r[i], -c[j], m[e], *wit[e]))
    return sv,m,r,c

def direct(B,m):
    n = len(B)
    full = (1 << n)-1
    assert len(set(m)) == n and all(B[i] >> m[i] & 1 for i in range(n))
    out = [mask(v for v in range(n) if u != v and B[u] >> m[v] & 1)
           for u in range(n)]
    def reach(u,S):
        q = seen = 1 << u
        while q:
            b = q & -q
            q ^= b
            a = out[b.bit_length()-1] & ~(S | seen)
            seen |= a
            q |= a
        return seen
    sets = [mask(t) for z in range(3) for t in combinations(range(n),z)]
    counts = Counter(S.bit_count() for S in sets
                     if all(reach(u,S) == full ^ S for u in bits(full ^ S)))
    assert counts == {0:1,1:n,2:n*(n-1)//2}
    deg = [(x.bit_count(),sum(y >> u & 1 for y in out)) for u,x in enumerate(out)]
    assert (3,3) not in deg and any(min(d)>3 for d in deg)
    w = []
    for u in range(n):
        for v in bits(out[u]):
            out[u] ^= 1 << v
            S = next(S for S in sets if not (S & ((1 << u)|(1 << v)))
                     and not reach(u,S) & (1 << v))
            w.append((u,v,S))
            out[u] ^= 1 << v
    print("CERTIFIED", n, "B rows", B, "matching", m, "direct strong counts",
          dict(counts), "degrees (out,in)", deg, "arc witnesses (tail,head,S-mask)", w,
          flush=True)

def circulants(n):
    units = [a for a in range(n) if gcd(n,a)==1]
    todo = set(combinations(range(n),6))
    while todo:
        T = min(todo)
        orb = {tuple(sorted((a*j+b)%n for j in T)) for a in units for b in range(n)}
        todo -= orb
        P = tuple(mask((i+j)%n for j in T) for i in range(n))
        yield T,len(orb),P

def main():
    deadline = monotonic()+265
    jobs = []
    answer = {}
    weight = {}
    for n in (11,12):
        dom = Domain(n)
        for T,mult,P in circulants(n):
            key = n,T
            weight[key] = mult
            if monotonic() >= deadline:
                answer[key] = "not-run"
                continue
            fs = rectangles(P)
            if fs is None:
                answer[key] = "nonexpanding"
                continue
            cases = role_cases(P,fs,dom)
            if not cases:
                answer[key] = "role-excluded"
            else:
                jobs.append((key,P,fs,cases))
        print("order", n, "role-filter survivor counts by shift representative",
              [(key[1],len(cases)) for key,P,fs,cases in jobs if key[0]==n],
              flush=True)
    jobs.sort(key=lambda job:len(job[3]))
    solved_roles = Counter()
    for budget in (1800,18000,120000):
        pending = []
        for idx,(key,P,fs,cases) in enumerate(jobs):
            n,T = key
            if monotonic() >= deadline:
                pending.extend(jobs[idx:])
                break
            until = monotonic()+max(0.25,(deadline-monotonic())/(len(jobs)-idx))
            sv,m,r,c = formula(P,fs)
            left = []
            for pos,(R,C) in enumerate(cases):
                if monotonic() >= until:
                    left.extend(cases[pos:])
                    break
                ass = [v if R >> i & 1 else -v for i,v in enumerate(r)]
                ass += [v if C >> j & 1 else -v for j,v in enumerate(c)]
                sv.conf_budget(budget)
                yes = sv.solve_limited(assumptions=ass)
                if yes is None:
                    left.append((R,C))
                elif yes:
                    on = set(x for x in sv.get_model() if x>0)
                    B = tuple(mask(j for j in bits(P[i]) if n*i+j+1 in on)
                              for i in range(n))
                    M = tuple(next(j for j in bits(P[i]) if m[n*i+j] in on)
                              for i in range(n))
                    print("SAT parent shifts",T,flush=True)
                    direct(B,M)
                    sv.delete()
                    return
                else:
                    solved_roles[n] += 1
            sv.delete()
            if left:
                pending.append((key,P,fs,left))
            else:
                answer[key] = "role-plus-SAT-excluded"
        jobs = pending
        if not jobs or monotonic() >= deadline:
            break
    for key,P,fs,left in jobs:
        answer[key] = "unresolved"
    for n in (11,12):
        classes, sets = Counter(), Counter()
        for key,mult in weight.items():
            if key[0] == n:
                classes[answer[key]] += 1
                sets[answer[key]] += mult
        print("order", n, "final classes", dict(classes), "labeled shift sets",
              dict(sets), "individual role cases proved UNSAT", solved_roles[n],
              "remaining cases", [(key[1],len(left)) for key,P,fs,left in jobs
                                  if key[0]==n], flush=True)

main()
```
