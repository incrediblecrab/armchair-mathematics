```python
from collections import Counter
from itertools import combinations
from math import exp
from random import Random
from time import monotonic
import numpy as np
from scipy.optimize import linear_sum_assignment

previous = {
    9: (464,449,452,488,39,15,62,315,151),
    10: (440,913,736,484,864,624,71,15,31,527),
    11: (898,1409,1921,808,1952,51,99,542,1102,117,93),
}

def search(m, seconds):
    rng = Random(20261203 + m)
    z = (1 << m) - 1
    bits = tuple(1 << i for i in range(m))
    masks = range(z + 1)
    ids = [tuple(i for i in range(m) if w >> i & 1) for w in masks]
    table = np.array([[int(bool(w & b)) for b in bits] for w in masks], dtype=np.int16)
    V = sum(1 << u for u in masks if 1 <= u.bit_count() <= m-3)
    planes = [sum(1 << u for u in masks if u.bit_count() >> j & 1) & V
              for j in range((2*m).bit_length())]
    subs = [1]
    for s in range(1,z+1):
        b = s & -s
        x = subs[s ^ b]
        subs.append(x | x << b)
    miss = [V & subs[z ^ w] for w in masks]
    uniq = [[(i,miss[w ^ bits[i]] & ~miss[bits[i]]) for i in ids[w]] for w in masks]
    tested = feasible = 0

    def transpose(a):
        return tuple(sum(bits[j] for j,w in enumerate(a) if w & b) for b in bits)

    def evaluate(c):
        nonlocal tested, feasible
        tested += 1
        if any(w.bit_count() < 4 for w in c):
            return
        high = four = three = two = one = 0
        for w in c:
            high |= four & w
            four |= three & w
            three |= two & w
            two |= one & w
            one |= w
        if four != z or high.bit_count() + sum(w.bit_count()>4 for w in c) < m:
            return
        allow = [w if w.bit_count()>4 else w & high for w in c]
        if not all(allow):
            return
        p = planes[:]
        for w in c:
            carry = miss[w]
            j = 0
            while carry:
                old = p[j]
                p[j] = old ^ carry
                carry &= old
                j += 1
        gt, tight = 0, V
        for j,q in enumerate(p):
            if (m-3) >> j & 1:
                gt &= q
                tight &= q
            else:
                gt |= q
                tight &= ~q
        if gt:
            return
        F = tuple(sum(bits[i] for i,h in uniq[w] if (high >> i & 1) and not (tight & h))
                  if w.bit_count() > 4 else 0 for w in c)
        W = (m+1)*table[allow] + table[list(F)]
        a, b = linear_sum_assignment(W, maximize=True)
        used, cover = divmod(int(W[a,b].sum()), m+1)
        if used != m:
            return
        feasible += 1
        return sum(w.bit_count() for w in F)-cover, F, tuple(map(int,b))

    def direct(c, state):
        score,F,P = state
        D = [sum(bits[P[j]] for j,w in enumerate(c) if w & bits[i] and P[j]!=i)
             for i in range(m)]
        live = [z ^ sum(bits[i] for i in s) for k in range(3)
                for s in combinations(range(m),k)]
        def reach(i,L):
            seen = todo = bits[i]
            while todo:
                b = todo & -todo
                new = D[b.bit_length()-1] & L & ~seen
                todo = (todo ^ b) | new
                seen |= new
            return seen
        assert all(reach(i,L)==L for L in live for i in ids[L])
        deg = [(x.bit_count(),y.bit_count()) for x,y in zip(D,transpose(D))]
        assert all(min(p)>=3 and max(p)>3 for p in deg)
        surplus, cert = [], []
        for i,w in enumerate(D):
            for j in ids[w]:
                D[i] ^= bits[j]
                for L in live:
                    if L & bits[i] and L & bits[j] and not reach(i,L) & bits[j]:
                        cert.append((i,j,ids[z ^ L]))
                        break
                else:
                    surplus.append((i,j))
                D[i] ^= bits[j]
        assert surplus == sorted((i,P[j]) for j,w in enumerate(F) for i in ids[w] if i!=P[j])
        assert len(surplus)==score
        print("DIRECT",m,"G_cols",c,"M_right_to_left",P,"F_cols",F,"D_rows",D,
              "degrees(out,in)",deg,"S_pass",len(live),"critical",len(cert),
              "surplus",surplus,flush=True)
        if not score:
            print("ALL_CRITICAL_WITNESSES",cert,flush=True)

    def fresh(style):
        # Every start is a feasible deletion path from the complete graph.
        c = [z]*m
        state = evaluate(c)
        edges = []
        a = rng.randrange(4,m-3)
        for j in range(m):
            for i in range(m):
                if style == 0:
                    bias = 0
                elif style == 1:
                    bias = int((i-j)%m < 4)
                elif style == 2:
                    bias = int((i<a)==(j<a))
                else:
                    bias = int((i-j)%m < 4) + 0.6*int((i<a)==(j<a))
                edges.append((rng.random()+bias*rng.uniform(.65,1.25),i,j))
        for _,i,j in sorted(edges):
            if state[1][j] & bits[i]:
                c[j] ^= bits[i]
                t = evaluate(c)
                if t is None:
                    c[j] ^= bits[i]
                else:
                    state = t
        return tuple(c),state

    def move(c, state):
        s,F,P = state
        q = rng.random()
        j = rng.randrange(m)
        ans = list(c)
        if q < .20:
            # Add or remove one edge; an allowed matching is chosen anew.
            if q < .10:
                if not F[j]:
                    return
                ans[j] ^= bits[rng.choice(ids[F[j]])]
            else:
                if c[j]==z:
                    return
                ans[j] |= bits[rng.choice(ids[z ^ c[j]])]
        elif q < .42:
            j,h = rng.sample(range(m),2)
            v = c[j] & ~c[h]
            if not v:
                return
            b = bits[rng.choice(ids[v])]
            ans[j] ^= b
            ans[h] ^= b
        elif q < .62:
            if c[j]==z:
                return
            ans[j] ^= bits[rng.choice(ids[c[j]])] | bits[rng.choice(ids[z ^ c[j]])]
        elif q < .92:
            j,h = rng.sample(range(m),2)
            x,y = c[j] & ~c[h], c[h] & ~c[j]
            if not x or not y:
                return
            t = bits[rng.choice(ids[x])] | bits[rng.choice(ids[y])]
            ans[j] ^= t
            ans[h] ^= t
        else:
            h = rng.randrange(m)
            if c[h]==z or not F[j]:
                return
            i = rng.choice(ids[F[j]])
            k = rng.choice(ids[z ^ c[h]])
            ans[j] ^= bits[i]
            ans[h] ^= bits[k]
        return tuple(ans)

    c = transpose(previous[m])
    st = evaluate(c)
    assert st[0]==(9 if m==11 else 8)
    best = (c,st)
    archive = {c:st}
    outcomes = Counter()
    end = monotonic()+seconds
    restarts = 0
    while monotonic()<end and best[1][0]:
        if restarts%5==0:
            c,st = fresh((restarts//5)%4)
        elif restarts%5==1:
            c,st = best
        else:
            c = rng.choice(list(archive))
            st = archive[c]
        local = (c,st)
        temp0 = rng.choice([.35,.65,1.15,1.7])
        steps = rng.choice([700,1300,2000])
        for t in range(steps):
            cand = move(c,st)
            if cand is None:
                continue
            new = evaluate(cand)
            if new is None:
                continue
            if new[0] < local[1][0]:
                local = (cand,new)
            if new[0]<best[1][0]:
                best = (cand,new)
                print("IMPROVEMENT",m,"score",new[0],"tested",tested,flush=True)
                if not new[0]:
                    break
            d = new[0]-st[0]
            temp = .07 + temp0*(1-t/steps)**1.4
            if d<=0 or rng.random()<exp(-d/temp):
                c,st = cand,new
                if st[0]==local[1][0] and rng.random()<.12:
                    local = (c,st)
        restarts += 1
        outcomes[local[1][0]] += 1
        archive[local[0]] = local[1]
        if len(archive)>35:
            worst = max(v[0] for v in archive.values())
            del archive[rng.choice([a for a,v in archive.items() if v[0]==worst])]
    print("ORDER",m,"evaluations",tested,"feasible",feasible,"restart_minima",
          sorted(outcomes.items()),flush=True)
    direct(*best)
    return best[1][0]

for m in (9,10,11):
    if search(m,76)==0:
        break
```
