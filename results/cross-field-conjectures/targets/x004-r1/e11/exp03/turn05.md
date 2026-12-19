```python
from collections import Counter, deque
from functools import cache
from random import Random

# Can ANY point on a two-tie face close a path for the sampled truths?
# Build an outer graph allowing fresh utility gaps at each edge, and requiring
# only strict profitability. A DAG here excludes cycles for all fixed utilities
# in the cone, including every possible best-response tie-breaking rule.
def cut(r, i, c):
    p = r[i]
    p = p[:c-1] + p[c-1:c+1][::-1] + p[c+1:]
    return (r[0], p) if i else (p, r[1])

def test(q, groups=()):
    m = len(q)
    k = m // 2
    truth = (bytes(range(m)), bytes(q))
    bits = tuple(1 << x for x in range(m))
    full = (1 << m) - 1
    tops = []
    for p in truth:
        mask = 0
        row = []
        for x in p[:-1]:
            mask |= bits[x]
            row.append(mask)
        tops.append(row)
    partition = list(groups) + [(j,) for j in range(m-1)
                                if all(j not in group for group in groups)]

    @cache
    def flags(i, plus, minus):
        D = [(plus & t).bit_count() - (minus & t).bit_count() for t in tops[i]]
        if max(D) <= 0:
            return 0
        # Gain = sum_j gap[j]*D[j], with positive gaps. For the mirror
        # cone gap[j]=gap[m-2-j]; grouped gaps get one common coefficient.
        f = 1
        if any(D[j] + D[-1-j] > 0 for j in range(k)):
            f |= 2
        if groups and (i == 1 or any(sum(D[j] for j in g) > 0 for g in partition)):
            f |= 4
        return f

    @cache
    def rr(p, q):
        taken = second = x = y = 0
        for _ in range(k):
            while taken & bits[p[x]]:
                x += 1
            taken |= bits[p[x]]
            x += 1
            while taken & bits[q[y]]:
                y += 1
            z = bits[q[y]]
            y += 1
            taken |= z
            second |= z
        return second

    states = [truth]
    ids = {truth: 0}
    graph = []
    for r in states:
        z = rr(*r)
        es = []
        for i in (0, 1):
            own = z if i else full ^ z
            for c in range(1, m):
                # If this cut changes the trace, the mover picked its upper
                # endpoint in the original trace at the first differing turn.
                if not own & bits[r[i][c-1]]:
                    continue
                s = cut(r, i, c)
                zz = rr(*s)
                if z == zz:
                    continue
                new = zz if i else full ^ zz
                f = flags(i, new & ~own, own & ~new)
                if not f:
                    continue
                v = ids.get(s)
                if v is None:
                    v = ids[s] = len(states)
                    states.append(s)
                es.append((v, i, c, f))
        graph.append(es)

    def closing_path(flag):
        path = []
        active = {0: 0}
        visited = {0}
        stack = [(0, iter(graph[0]))]
        while stack:
            u, it = stack[-1]
            edge = next(it, None)
            if edge is None:
                del active[u]
                stack.pop()
                if path:
                    path.pop()
                continue
            v, i, c, f = edge
            if not f & flag:
                continue
            if v in active:
                return path + [(i, c)], active[v]
            if v not in visited:
                path.append((i, c))
                active[v] = len(path)
                visited.add(v)
                stack.append((v, iter(graph[v])))
        raise AssertionError("no loop extracted")

    def try_certificate(flag, path, repeat):
        # LP only proposes fixed utilities. Accept only if independently
        # replayed with integer arithmetic over every cut and the stay bid.
        from fractions import Fraction
        from math import lcm
        from scipy.optimize import linprog
        rows, rhs = [[], []], [[], []]
        r = truth
        for i, c in path:
            reports = [r] + [cut(r, i, j) for j in range(1, m)]
            bundles = [rr(*s) if i else full ^ rr(*s) for s in reports]
            for j, b in enumerate(bundles):
                rows[i].append([(b&t).bit_count()-(bundles[c]&t).bit_count()
                                for t in tops[i]])
                rhs[i].append(-int(j == 0))
            r = reports[c]
        U = []
        for i in (0, 1):
            eq = []
            pairs = ([(j,m-2-j) for j in range(k)] if flag == 2 else
                     [(g[0],j) for g in groups for j in g[1:]]
                     if flag == 4 and i == 0 else [])
            for j, h in pairs:
                a = [0]*(m-1)
                a[j], a[h] = 1, -1
                eq.append(a)
            sol = linprog([1]*(m-1), A_ub=rows[i] or None, b_ub=rhs[i] or None,
                          A_eq=eq or None, b_eq=[0]*len(eq) or None,
                          bounds=(1, None), method="highs")
            if not sol.success:
                return None
            g = [Fraction(float(x)).limit_denominator(10**7) for x in sol.x]
            den = lcm(*(x.denominator for x in g))
            g = [int(x*den) for x in g]
            if min(g) < 1 or any(g[j] != g[h] for j,h in pairs):
                return None
            U.append([sum(g[j:]) for j in range(m)])
        r = truth
        trace = [r]
        cert = []
        for i,c in path:
            scores = []
            for s in [r] + [cut(r,i,j) for j in range(1,m)]:
                left = set(range(m))
                own = set()
                for t in range(m):
                    x = next(x for x in s[t%2] if x in left)
                    left.remove(x)
                    if t%2 == i:
                        own.add(x)
                scores.append(sum(v for x,v in zip(truth[i],U[i]) if x in own))
            if not scores[c] == max(scores) > scores[0]:
                return None
            cert.append((i+1,c,scores))
            r = cut(r,i,c)
            trace.append(r)
        assert trace[-1] == trace[repeat]
        return dict(truth=[list(p) for p in truth], values_by_rank=U,
                    repeat_of=repeat, rows_agent_cut_full_menu=cert)

    def measure(flag):
        reach = [0]
        seen = {0}
        indeg = [0]*len(graph)
        edges = sinks = 0
        for u in reach:
            outgoing = 0
            for v, _, _, f in graph[u]:
                if f & flag:
                    outgoing += 1
                    indeg[v] += 1
                    if v not in seen:
                        seen.add(v)
                        reach.append(v)
            edges += outgoing
            sinks += outgoing == 0
        height = [0]*len(graph)
        queue = deque(u for u in reach if indeg[u] == 0)
        done = 0
        while queue:
            u = queue.popleft()
            done += 1
            for v, _, _, f in graph[u]:
                if f & flag:
                    height[v] = max(height[v], height[u]+1)
                    indeg[v] -= 1
                    if not indeg[v]:
                        queue.append(v)
        cyclic = done != len(reach)
        if cyclic:
            path, repeat = closing_path(flag)
            cert = try_certificate(flag, path, repeat)
            if cert is not None:
                print("EXACT_COUNTEREXAMPLE", cert, flush=True)
                raise SystemExit
            print("OUTER_LOOP_ONLY", flag, list(q), repeat,
                  [(i+1,c) for i,c in path], flush=True)
        else:
            assert all(height[u] < height[v] for u in reach
                       for v,_,_,f in graph[u] if f & flag)
        return len(reach), edges, sinks, max(height) if not cyclic else None

    result = {f: measure(f) for f in ((1,2,4) if groups else (1,2))}
    rr.cache_clear()
    flags.cache_clear()
    return result

sample_witness = (12,2,10,3,4,1,11,5,8,0,7,9,6)
control_witness = (12,2,10,3,4,1,11,5,8,7,0,9,6)
for q,groups in [(sample_witness,((2,3,8),)), (control_witness,((3,8),(4,7)))]:
    result = test(q,groups)
    print("WITNESS_OUTER_GRAPHS",q,"equal_gap_groups",groups,
          "1=all,2=mirror,4=witness_face; V,E,sinks,longest",result,flush=True)
    if q == sample_witness:
        assert result[4] == (532,1100,30,26)

for m in (13,15):
    rng = Random(315000+m)
    seen = set()
    counts = {1: Counter(), 2: Counter()}
    longest = {1: 0, 2: 0}
    while len(seen) < 1024:
        q = bytes(rng.sample(range(m),m))
        if q in seen:
            continue
        seen.add(q)
        for f,(v,e,s,h) in test(q).items():
            counts[f].update(truths=1,vertices=v,edges=e,sinks=s,cyclic=int(h is None))
            if h is not None:
                longest[f] = max(longest[f],h)
        if len(seen) % 512 == 0:
            print("SEEDED_OUTER_GRAPHS",m,len(seen),
                  {label:(dict(counts[f]),longest[f]) for f,label in
                   [(1,"all_consistent_utilities"),(2,"whole_mirror_cone")]},flush=True)
```
