```python
from itertools import product
from functools import lru_cache
from collections import Counter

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

# Seek a two-move feedback witness using only pairs of core items:
# a suffix-switching A move from truth, immediately followed by a B move
# changing the opponent's gain AND actual best-response status for an A cut.
def test(k,T):
    m = 2*k+2
    full = (1<<m)-1
    bits = tuple(1<<g for g in range(m))
    # (h,t): Borda plus t on the true top h items. Both agents can choose independently.
    schedules = [(0,0)]+[(h,t) for t in (1,2,3,4,6,9,16) for h in range(1,m)]
    tops = [[sum(bits[g] for g in r[:h]) for h in range(m)] for r in T]

    @lru_cache(None)
    def rr(p):
        seen = own = end = 0
        pos = [0,0]
        for turn in range(m):
            i = turn%2
            r = p[i]
            while bits[r[pos[i]]] & seen:
                pos[i] += 1
            g = r[pos[i]]
            seen |= bits[g]
            if not i:
                own |= bits[g]
            if not k <= g < 2*k:
                end = turn+1
        return own,end

    @lru_cache(None)
    def pay(i,first):
        mask = full^first if i else first
        borda = sum(m-1-j for j,g in enumerate(T[i]) if bits[g]&mask)
        counts = [(top&mask).bit_count() for top in tops[i]]
        return tuple(borda+t*counts[h] for h,t in schedules)

    @lru_cache(None)
    def menu(p,i):
        opts = [pay(i,rr(p)[0])]
        opts.extend(pay(i,rr(sw(p,i,j))[0]) for j in range(m-1))
        return opts,tuple(map(max,zip(*opts)))

    def legal(p,i,j):
        opts,best = menu(p,i)
        return {s for s,(x,b,z) in enumerate(zip(opts[j+1],best,opts[0])) if x==b and x>z}

    def gains(p,i,j,s):
        opts,best = menu(p,i)
        return opts[j+1][s]-opts[0][s],best[s]-opts[0][s]

    out = {}
    _,start = rr(T)
    for i in (0,1):
        for a in range(m-1):
            if max(T[i][a:a+2]) >= k:
                continue
            P = sw(T,i,a)
            _,end = rr(P)
            if max(start,end)==m or (start-end)%2==0:
                continue
            I = legal(T,i,a)
            if not I:
                continue
            for j in (1-i,i):
                u = 1-j
                for b in range(m-1):
                    if not all(k<=g<2*k for g in P[j][b:b+2]):
                        continue
                    J = legal(P,j,b)
                    if i==j:
                        J &= I
                    if not J:
                        continue
                    Q = sw(P,j,b)
                    for c in range(m-1):
                        if max(P[u][c:c+2])>=k:
                            continue
                        category = ("same early cut, opposite late mover" if u==i and a==c
                                    else "different early cut, opposite late mover" if u==i
                                    else "same mover for first two moves")
                        if category in out:
                            continue
                        for s in sorted(I) if u==i else range(len(schedules)):
                            g0,b0 = gains(P,u,c,s)
                            g1,b1 = gains(Q,u,c,s)
                            # Actual membership in argmax changes, not just eligibility to move.
                            if g0==g1 or (g0==b0)==(g1==b1):
                                continue
                            if not ((g0==b0 and g0>0) or (g1==b1 and g1>0)):
                                continue
                            S = [None,None]
                            S[u],S[j] = s,min(J)
                            out[category] = dict(truth=T,utility_parameters=[schedules[d] for d in S],
                                moves=[(i+1,a+1),(j+1,b+1)],tested_cut=(u+1,c+1),
                                suffix_turns=(start+1,end+1),
                                move_gains_and_maxima=[gains(T,i,a,S[i]),gains(P,j,b,S[j])],
                                tested_gain_and_max_before_after=[(g0,b0),(g1,b1)])
                            break
    rr.cache_clear()
    pay.cache_clear()
    menu.cache_clear()
    return out

for k,chosen in orders.items():
    A = tuple(range(k))
    B = tuple(range(k,2*k))
    counts = Counter()
    witnesses = {}
    for a,b in product(chosen,repeat=2):
        for i,j,h,l in product((1,k-1),repeat=4):
            T = (ins(A,2*k,i)+ins(B,2*k+1,j),
                 ins(a,2*k+1,h)+ins(tuple(k+z for z in b),2*k,l))
            D = test(k,T)
            counts.update(D.keys())
            for key,ex in D.items():
                witnesses.setdefault(key,ex)
    print("m",2*k+2,"two-move pure-core feedback: truths by category",dict(counts))
    for key,ex in witnesses.items():
        print(key,ex)
```
