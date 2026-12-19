```python
from collections import Counter
from functools import cache
from itertools import combinations

@cache
def partitions(n, top):
    if n == 0:
        return ((),)
    return tuple((w,) + r for w in range(min(n, top), 0, -1)
                 for r in partitions(n-w, w))

def budgets(n, q, lo):
    if q == 1:
        if n >= lo:
            yield (n,)
        return
    for k in range(lo, n//q+1):
        for rest in budgets(n-k, q-1, k):
            yield (k,) + rest

@cache
def ray_options(p, m, q, k, outside):
    maxpop = min(2*k-m-1, p-1-m-k, p-m-q+1)
    return tuple((r, a, len(r)) for a in range(1, maxpop+1)
                 for r in partitions(a, min(m, k-m+1))
                 if sum(r[q-2:]) <= outside)

def rank_reserve(m, rays):
    q = len(rays)
    lists = []
    for t in range(1, m+1):
        if sum(r[0] >= t for r in rays) < 2:
            break
        n = 1 + sum(sum(w >= t for w in r) for r in rays)
        lists.append([2*t-1] * max(0, (n+4)//2-q))
    for i, r in enumerate(rays):
        b = max(s[0] for j, s in enumerate(rays) if i != j)
        lists.append([b+w-1 for w in r[q-2:]])
    return sum(max((v[j] for v in lists if j < len(v)), default=0)
               for j in range(max(map(len, lists), default=0)))

def profiles_for_budget(p, m, k):
    q = len(k)
    outside = p-1-sum(k)
    opts = [ray_options(p, m, q, x, outside) for x in k]
    if not all(opts):
        return
    maxsuffix = [0]*(q+1)
    for i in reversed(range(q)):
        maxsuffix[i] = maxsuffix[i+1] + max(a for r,a,l in opts[i])
    def rec(i, rays, pop, lengths):
        if lengths < q-i or not q-i <= pop <= maxsuffix[i]:
            return
        if i == q:
            if rank_reserve(m, rays) <= outside:
                yield rays
            return
        for r, a, l in opts[i]:
            if a > pop-(q-i-1):
                break
            if a+maxsuffix[i+1] < pop or l+q-i-1 > lengths:
                continue
            if i and k[i] == k[i-1] and r < rays[-1]:
                continue
            yield from rec(i+1, rays+(r,), pop-a, lengths-l)
    yield from rec(0, (), p-m, 2*(q+outside)-4)

@cache
def domains(p, m, b, anchor_chords):
    A = range(m)
    B = range(b)
    C = frozenset(x % p for x in range(1-m, b))
    result = []
    for t in range(2, p):
        allowed = {z for z in range(p) if
                   all((z-a)*pow(t,-1,p) % p in C for a in A)}
        if anchor_chords:
            allowed &= {z for z in range(p) if
                        all((z-y)*pow(t-1,-1,p) % p in C for y in B)}
        if allowed:
            result.append((t, tuple(sorted(allowed))))
    return tuple(result)

def enough(ray, dom):
    sizes = sorted((len(z) for t,z in dom), reverse=True)
    return len(sizes) >= len(ray)-1 and all(n >= w for n,w in zip(sizes,ray[1:]))

@cache
def all_chords(p, m, ray):
    b = ray[0]
    C = {x % p for x in range(1-m,b)}
    dom = domains(p,m,b,True)
    if not enough(ray,dom):
        return False
    def rec(i, chosen):
        if i == len(ray):
            return True
        for t,Z in dom:
            if any(t == s for s,Y in chosen):
                continue
            if i > 1 and ray[i] == ray[i-1] and t < chosen[-1][0]:
                continue
            valid = [z for z in Z if all((z-y)*pow((t-s)%p,-1,p)%p in C
                                         for s,Y in chosen for y in Y)]
            for Y in combinations(valid,ray[i]):
                if rec(i+1,chosen+((t,Y),)):
                    return True
        return False
    return rec(1,())

for p, expected in [(23,(2,2)), (29,(61,56))]:
    hist = Counter()
    witnesses = Counter()
    profiles = set()
    signatures = set()
    for m in range(3,(p-1)//3+1):
        for q in range(3,(p-1)//m+1):
            for total in range(m*q,p):
                for k in budgets(total,q,m):
                    for rays in profiles_for_budget(p,m,k):
                        hist['input'] += 1
                        profiles.add((m,tuple(sorted(rays))))
                        tight = [r for x,r in zip(k,rays) if x == m+r[0]-1 <= p-2]
                        assert any(r[0] >= 2 for r in tight)
                        if all(r.count(r[0]) <= 2 for r in tight):
                            hist['multiplicity <= 2'] += 1
                        for r in tight:
                            signatures.add((m,r[0]))
                        stages = [
                            ('axis intersection', [r for r in tight if not enough(
                                r,domains(p,m,r[0],False))]),
                            ('marked-fiber chords', [r for r in tight if not enough(
                                r,domains(p,m,r[0],True))]),
                            ('other chords', [r for r in tight if not all_chords(p,m,r)])]
                        for name, bad in stages:
                            if bad:
                                r = min(bad,key=lambda r:(len(r),r))
                                witnesses[name,m,r] += 1
                                break
                            hist['passing '+name] += 1
                        else:
                            print('unexcluded:',p,m,rays,k)
    assert (hist['input'],len(profiles)) == expected
    print('p',p,'budget-first independent enumeration:',dict(hist),
          'distinct profiles',len(profiles))
    print('first failing stage, m, one witness ray, number of assignments:')
    for key,n in sorted(witnesses.items()):
        print(key,n)
    print('nonempty extra-fiber domains after chords to the marked fiber; '
          'entries are (t, allowed heights), with A=[0,m), B_1=[0,b):')
    for m,b in sorted(signatures):
        print('m,b =', (m,b), domains(p,m,b,True))
```
