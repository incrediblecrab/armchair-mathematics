```python
from itertools import product
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import lcm
from scipy.optimize import linprog

orders = {
    5: [(3,1,2,4,0),(3,2,0,4,1),(1,3,2,4,0),(3,1,0,4,2)],
    6: [(3,5,2,1,0,4),(5,1,3,2,0,4),(5,2,3,1,0,4),(1,5,3,2,0,4)]
}

def ins(r,x,h):
    return r[:h]+(x,)+r[h:]

def sw(p,i,j):
    r = p[i]
    w = r[:j]+(r[j+1],r[j])+r[j+2:]
    return (p[0],w) if i else (w,p[1])

def probe(k,T,budget):
    m = 2*k+2
    bits = tuple(1<<g for g in range(m))
    full = (1<<m)-1
    high = sum(16<<(5*h) for h in range(m-1))
    tops = [tuple(sum(bits[g] for g in r[:h]) for h in range(1,m)) for r in T]

    @lru_cache(None)
    def rr(p):
        seen = own = end = 0
        pos = [0,0]
        forks = [[],[]]
        for t in range(m):
            i = t&1
            r = p[i]
            j = pos[i]
            while bits[r[j]]&seen:
                j += 1
            g = r[j]
            if j+1<m and not bits[r[j+1]]&seen:
                forks[i].append(j)
            pos[i] = j+1
            seen |= bits[g]
            if not i:
                own |= bits[g]
            if not k<=g<2*k:
                end = t+1
        return own,end,forks

    @lru_cache(None)
    def code(i,own):
        own = full^own if i else own
        return sum((own&top).bit_count()<<(5*h) for h,top in enumerate(tops[i]))

    def ge(a,b):
        # No lane borrows: counts are at most seven.
        return (((a|high)-b)&high)==high

    @lru_cache(None)
    def menu(p,i):
        own,_,forks = rr(p)
        base = code(i,own)
        a = [base]*m
        for j in forks[i]:
            a[j+1] = code(i,rr(sw(p,i,j))[0])
        vals = frozenset(a)
        # Necessary for a strict BR: not stay-equivalent, not strictly
        # dominated in truthful top counts by any option.
        allowed = tuple(j for j in forks[i] if a[j+1]!=base
                        and not any(z!=a[j+1] and ge(z,a[j+1]) for z in vals))
        return a,vals,allowed

    def diff(a,b):
        return tuple(((a>>(5*h))&15)-((b>>(5*h))&15) for h in range(m-1))

    def solve(rows):
        if not rows:
            return (1,)*(m-1)
        if not budget[0]:
            return None
        budget[0] -= 1
        rows = sorted(set(rows))
        lp = linprog([1]*(m-1),
                     A_ub=[[-x for x in d] for d,_ in rows],
                     b_ub=[-b for _,b in rows],bounds=(1,None),method="highs")
        if not lp.success:
            return None
        q = [Fraction(float(x)).limit_denominator(1000000) for x in lp.x]
        den = lcm(*(x.denominator for x in q))
        d = tuple(int(den*x) for x in q)
        assert min(d)>=1 and all(sum(x*y for x,y in zip(row,d))>=b for row,b in rows)
        return d

    def brrows(p,i,j):
        a,vals,_ = menu(p,i)
        v = a[j+1]
        return [(diff(v,a[0]),1)]+[(diff(v,z),0) for z in vals if z!=v]

    def replay(moves,gaps,watch,c):
        # Independent direct RR, all adjacent cuts, no fork or dominance filter.
        vals = [{g:sum(gaps[i][h:]) for h,g in enumerate(T[i])} for i in (0,1)]
        def direct(p,i):
            left = set(range(m))
            val = end = 0
            for t in range(m):
                g = next(g for g in p[t%2] if g in left)
                left.remove(g)
                if t%2==i:
                    val += vals[i][g]
                if not k<=g<2*k:
                    end = t+1
            return val,end
        def gains(p,i):
            v = direct(p,i)[0]
            a = [direct(sw(p,i,j),i)[0]-v for j in range(m-1)]
            return a,max(0,*a)
        p = T
        hist,switches = [],[]
        for n,(i,j) in enumerate(moves):
            a,best = gains(p,i)
            assert a[j]==best and best>0
            q = sw(p,i,j)
            s,e = direct(p,i)[1],direct(q,i)[1]
            if i==watch and max(p[i][j:j+2])<k and max(s,e)<m and (s-e)%2:
                switches.append((n+1,s+1,e+1))
            hist.append(best)
            if n==len(moves)-1:
                assert i==1-watch and all(k<=g<2*k for g in p[i][j:j+2])
                assert max(p[watch][c:c+2])<k
                a0,b0 = gains(p,watch)
                a1,b1 = gains(q,watch)
                assert a0[c]!=a1[c] and (a0[c]==b0)!=(a1[c]==b1)
                assert (a0[c]==b0 and b0>0) or (a1[c]==b1 and b1>0)
            p = q
        assert switches
        return dict(truth=T,gaps=gaps,moves=[(i+1,j+1) for i,j in moves],
                    strict_gains_equal_max=hist,switches_step_and_start_turns=switches,
                    tested_cut=(watch+1,c+1),gain_and_best_before_after=((a0[c],b0),(a1[c],b1)))

    root = (T,0)
    queue = [root]
    parent = {root:None}
    tags = set()
    witness = None
    for node in queue:
        p,flag = node
        for i in (0,1):
            u = 1-i
            for j in menu(p,i)[2]:
                q = sw(p,i,j)
                f = flag
                pair = p[i][j:j+2]
                if max(pair)<k:
                    s,e = rr(p)[1],rr(q)[1]
                    if max(s,e)<m and (s-e)%2:
                        f |= 1<<i
                dest = (q,f)
                if dest not in parent:
                    parent[dest] = node,(i,j)
                    queue.append(dest)
                if not all(k<=g<2*k for g in pair):
                    continue
                old,ov,oa = menu(p,u)
                new,nv,na = menu(q,u)
                for c in set(oa)|set(na):
                    if max(p[u][c:c+2])>=k:
                        continue
                    if new[c+1]-new[0]==old[c+1]-old[0]:
                        continue
                    for good,other,other_vals,ok in ((p,new,nv,oa),(q,old,ov,na)):
                        if c not in ok:
                            continue
                        w = other[c+1]
                        rivals = [z for z in other_vals if not ge(w,z)]
                        if not rivals:
                            continue
                        tags.add("ordinal candidate")
                        if not (flag & (1<<u)):
                            continue
                        tags.add("after same player's core switch")
                        if witness is not None or not budget[0]:
                            continue
                        moves = [(i,j)]
                        prev = node
                        while parent[prev] is not None:
                            prev,move = parent[prev]
                            moves.append(move)
                        moves.reverse()
                        rows = [[],[]]
                        r = T
                        for who,cut in moves:
                            rows[who].extend(brrows(r,who,cut))
                            r = sw(r,who,cut)
                        dg = solve(rows[i])
                        if dg is None:
                            continue
                        rows[u].extend(brrows(good,u,c))
                        d0,d1 = diff(old[c+1],old[0]),diff(new[c+1],new[0])
                        delta = tuple(y-x for x,y in zip(d0,d1))
                        for z,sgn in product(sorted(rivals),(1,-1)):
                            du = solve(rows[u]+[(diff(z,w),1),
                                               (tuple(sgn*x for x in delta),1)])
                            if du is not None:
                                gaps = [None,None]
                                gaps[i],gaps[u] = dg,du
                                witness = replay(moves,gaps,u,c)
                                tags.add("exact single-execution witness")
                                break
    return tags,witness

for k,chosen in orders.items():
    A = tuple(range(k))
    B = tuple(range(k,2*k))
    counts = Counter()
    best = None
    budget = [2000]
    for a,b in product(chosen,repeat=2):
        for i,j,h,l in product((1,k-1),repeat=4):
            T = (ins(A,2*k,i)+ins(B,2*k+1,j),
                 ins(a,2*k+1,h)+ins(tuple(k+z for z in b),2*k,l))
            tags,ex = probe(k,T,budget)
            counts.update(tags)
            if ex is not None and (best is None or len(ex["moves"])<len(best["moves"])):
                best = ex
    print("m",2*k+2,"pure-core diagnostic, truths:",dict(counts),
          "LP calls",2000-budget[0],"shortest found exact witness",best,flush=True)
```
