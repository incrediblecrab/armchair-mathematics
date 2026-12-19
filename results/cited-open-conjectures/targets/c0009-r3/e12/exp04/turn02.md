```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb, prod
from time import monotonic
from pysat.solvers import Glucose4

start = monotonic()
S, N = 19, 27
D = {0,4,5,9,10,14,15,18}
def orbit(w):
    return {v[k:]+v[:k] for v in (w,w[::-1]) for k in range(S)}

# Every four consecutive sites induce a red clique, so their total is
# at most six. Their 19 nonnegative deficits sum to 19*6 - 4*27 = 6.
profiles = {}
seen = set()
for tail in combinations_with_replacement(range(S),5):
    u = (0,)+tail
    d = tuple(u.count(i) for i in range(S))
    if d in seen:
        continue
    seen.update(orbit(d))
    m = [0]*S
    i = 0
    for _ in range(S-1):
        j = (i+4)%S
        m[j] = m[i]+d[i]-d[(i+1)%S]
        i = j
    q,r = divmod(N-sum(m),S)
    if r or min(m)+q < 0:
        continue
    m = tuple(t+q for t in m)
    assert all(sum(m[(i+k)%S] for k in range(4)) == 6-d[i] for i in range(S))
    m = min(orbit(m))
    e = sum(t*(t-1)//2+t*sum(m[(i+k)%S] for k in (1,2,3)) for i,t in enumerate(m))
    profiles[m] = comb(N,2)-e

def kind(m):
    return "has_empty" if min(m)==0 else "single_double" if max(m)==2 else "positive_with_triples"

target = min(orbit(tuple(1+int(i in D) for i in range(S))))
cases = sorted((m for m,e in profiles.items() if e>=231),
               key=lambda m:(m!=target, min(m)==0, max(m), m))
print("profile orbits before / after 231-blue filter",
      Counter(map(kind, profiles)), Counter(map(kind,cases)),
      "designated profile first", cases[0]==target, flush=True)

def direct(w):
    red = [[min((s-t)%S,(t-s)%S)<=3 for t in w] for s in w]
    hits = [0,0]
    for v in combinations(range(N),7):
        a,b,c,d,e,f,g = v
        hits[0] += red[a][g] and red[g][b] and red[b][f] and red[f][c] and red[c][e] and red[e][d]
        hits[1] += red[g][a] and red[a][f] and red[f][b] and red[b][e] and red[e][c] and red[c][d]
    blue = sum(not(red[a][b] or red[b][c] or red[c][d] or red[d][e] or red[e][a])
               for a,b,c,d,e in combinations(range(N),5))
    return hits,blue

def solve_profile(m, stats):
    site = [s for s,t in enumerate(m) for _ in range(t)]
    V = range(N)
    pairs = list(combinations(V,2))
    R = [[min((s-t)%S,(t-s)%S)<=3 for t in site] for s in site]
    p = [[0]*N for _ in V]
    with Glucose4() as sat:
        add = sat.add_clause
        nv = 0
        for i,j in pairs:
            nv += 1
            p[i][j],p[j][i] = nv,-nv
            if site[i]==site[j]:
                add([nv])
        for i,j,k in combinations(V,3):
            add([-p[i][j],-p[j][k],p[i][k]])
            add([p[i][j],p[j][k],-p[i][k]])
        cliques = {Q for s in range(S) for Q in combinations(
            [v for v in V if (site[v]-s)%S<4],6)}
        for Q in sorted(cliques):
            for y in Q:
                xs = [x for x in V if x not in Q and R[x][y]]
                for sign in (1,-1):
                    nv += 1
                    add([nv]+[-sign*p[z][y] for z in Q if z!=y])
                    for x in xs:
                        add([-nv]+[-sign*p[x][z] for z in Q])

        for cut in range(S):
            # One SAT branch represents every split at this cut, including
            # cuts inside tied anchors. h>0 selects the late lift.
            nv += 1
            gate = nv
            options = []
            for s in site:
                t = (s-cut+3)%S-3
                if t<=0:
                    nv += 1
                    options.append(((-nv,t),(nv,t+S)))
                else:
                    options.append(((0,t),))
            for i,j in pairs:
                for h,a in options[i]:
                    for k,b in options[j]:
                        if abs(a-b)>3:
                            add([-gate]+([-h] if h else [])+([-k] if k else [])
                                +[p[i][j] if a<b else p[j][i]])
            while sat.solve(assumptions=[gate]):
                pos = set(v for v in sat.get_model() if v>0)
                def true(v):
                    return (abs(v) in pos)==(v>0)
                w = sorted(V,key=lambda j:sum(true(p[i][j]) for i in V if i!=j))
                # DP: best path beginning at each endpoint and directed
                # inward within a strictly narrower interval.
                left = [(i,) for i in V]
                right = left.copy()
                bad = set()
                for width in range(1,N):
                    for i in range(N-width):
                        j = i+width
                        if R[w[i]][w[j]]:
                            f = (i,)+right[j]
                            g = (j,)+left[i]
                            for t in (f,g):
                                if len(t)>=7:
                                    bad.add(tuple(w[k] for k in sorted(t[:7])))
                            if len(f)>len(left[i]):
                                left[i]=f
                            if len(g)>len(right[j]):
                                right[j]=g
                stats["DP_orders"] += 1
                if not bad:
                    word = [site[v] for v in w]
                    anchors = []
                    for v in w:
                        lo, = [a for h,a in options[v] if not h or true(h)]
                        a = max(anchors[-1] if anchors else 0,lo)
                        assert a<=min(S,lo+3)
                        anchors.append(a)
                    cert = direct(word)
                    print("CANDIDATE",m,"cut",cut,"word",word,"anchors relative to cut",anchors,
                          "direct red and blue counts",cert,"denominators",comb(N,7),comb(N,5),flush=True)
                    assert cert==([0,0],0)
                    return True
                for Q in sorted(bad):
                    add([-p[a][b] for a,b in zip(Q,Q[1:])])
                stats["red_clauses"] += len(bad)
            add([-gate])
            stats["cuts_rejected"] += 1
    return False

done = Counter()
stats = Counter()
for idx,m in enumerate(cases):
    if monotonic()-start>245:
        break
    if solve_profile(m,stats):
        break
    done[kind(m)]+=1
    if idx==0 or (idx+1)%200==0:
        print("completed",idx+1,dict(done),dict(stats),"seconds",round(monotonic()-start,2),flush=True)
print("completed by class",dict(done),"total eligible",len(cases),
      "next index if unfinished",sum(done.values()),dict(stats),"seconds",round(monotonic()-start,2),flush=True)
```
