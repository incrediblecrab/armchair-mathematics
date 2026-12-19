```python
from itertools import product, combinations
from collections import Counter
import random
import numpy as np
from scipy.optimize import linear_sum_assignment

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def setup(k):
    if k == 3:
        return [255]*5 + [16383]*3 + [16383 ^ 31]*6, []
    X, Y = (1 << 10)-1, ((1 << 22)-1) ^ ((1 << 10)-1)
    P, Z = 63, 255 << 14
    Q = 255 << 6
    plants = [(0,14),(1,15),(10,16),(11,17)]
    a = [P|Z]*10 + [Q|Z]*12
    for r,c in plants:
        for i in bits((X if r < 10 else Y) ^ (1 << r)):
            a[i] &= ~(1 << c)
    return a, plants

def transpose(a):
    t = [0]*len(a)
    for i,m in enumerate(a):
        for j in bits(m):
            t[j] |= 1 << i
    return t

def witness(a,t,i,j,k):
    # For I={i} union J, the other rows J must avoid j.
    # Minimize |N(I)|-|I| by taking a maximum-deficiency J in
    # (rows avoiding j, columns outside N(i)).
    n = len(a)
    R = ((1 << n)-1) ^ t[j]
    need = k + 1 + R.bit_count() - a[i].bit_count()
    if need < 0:
        return 0
    mate = [-1]*n
    size = 0
    def aug(x):
        nonlocal seen
        m = a[x] & ~a[i] & ~seen
        while m:
            b = m & -m
            y = b.bit_length()-1
            seen |= b
            if mate[y] < 0 or aug(mate[y]):
                mate[y] = x
                return True
            m &= ~seen
        return False
    for x in bits(R):
        seen = 0
        if aug(x):
            size += 1
            if size > need:
                return 0
    assert size == need, ("input lacks expansion",i,j,size,need)
    J = R
    for x in mate:
        if x >= 0:
            J ^= 1 << x
    old = -1
    while J != old:
        old = J
        for x in bits(J):
            for y in bits(a[x] & ~a[i]):
                assert mate[y] >= 0
                J |= 1 << mate[y]
    I = J | (1 << i)
    U = 0
    for x in bits(I):
        U |= a[x]
    assert U.bit_count() == I.bit_count()+k and t[j] & I == 1 << i
    return I

def is_marked(a,t,i,j,k):
    if a[i].bit_count() == k+1 or t[j].bit_count() == k+1:
        return True
    return bool(witness(a,t,i,j,k))

def thin(k,seed,mode):
    a,plants = setup(k)
    t = transpose(a)
    n = len(a)
    rng = random.Random(seed)
    HR = set(rng.sample(range(n), n//2))
    HC = set(rng.sample(range(n), n-n//2))
    HR.update(i for i,j in plants)
    HC.update(j for i,j in plants)
    def priority(i,j):
        z = rng.random()
        if mode == 0: return z
        if mode == 1: return z + 0.9*((i in HR) != (j in HC))
        return z + 0.8*((i in HR) != (j in HC)) + 0.55*(i in HR and j in HC)
    cells = sorted((priority(i,j),i,j) for i in range(n) for j in bits(a[i])
                   if (i,j) not in plants)
    pr = {i for i,j in plants}
    pc = {j for i,j in plants}
    for _,i,j in cells:
        if i in pr and a[i].bit_count() <= k+2: continue
        if j in pc and t[j].bit_count() <= k+2: continue
        if not is_marked(a,t,i,j,k):
            a[i] ^= 1 << j
            t[j] ^= 1 << i
    return a,t,plants

def optimize(a,t,plants,k):
    n = len(a)
    unmarked = {(i,j) for i in range(n) for j in bits(a[i])
                if not is_marked(a,t,i,j,k)}
    restrictions = ([s for s in product((0,1), repeat=3) if 0 < sum(s) < 3]
                    if k == 3 else [()])
    best = [None,None]
    for v,(wu,wd) in enumerate(((n+1,1),(1,n*n+1))):
        C = np.full((n,n),10**7,dtype=np.int64)
        for i in range(n):
            for j in bits(a[i]):
                if (i,j) not in plants:
                    C[i,j] = (wd*int(a[i].bit_count()==t[j].bit_count()==k+1)
                              - wu*int((i,j) in unmarked))
        for s in restrictions:
            M = C.copy()
            for u,side in enumerate(s):
                if side == 0: M[5+u,5:] = 10**7
                else: M[5+u,:8] = 10**7
            r,p = linear_sum_assignment(M)
            if M[r,p].max() >= 10**7: continue
            p = tuple(map(int,p))
            rem = len(unmarked)-sum((i,j) in unmarked for i,j in enumerate(p))
            bad = sum(a[i].bit_count()==t[j].bit_count()==k+1 for i,j in enumerate(p))
            key = (rem,bad) if v == 0 else (bad,rem)
            rec = (key,p)
            if best[v] is None or rec < best[v]: best[v] = rec
    return best

def certify(a,t,p,k):
    n = len(a)
    pinv = {j:i for i,j in enumerate(p)}
    D = [sum(1 << pinv[j] for j in bits(m) if j != p[i]) for i,m in enumerate(a)]
    rev = transpose(D)
    F = (1 << n)-1
    checked = 0
    for s in range(k):
        for S in combinations(range(n),s):
            live = F ^ sum(1 << i for i in S)
            for adj in (D,rev):
                seen = live & -live
                todo = seen
                while todo:
                    b = todo & -todo
                    todo ^= b
                    more = adj[b.bit_length()-1] & live & ~seen
                    seen |= more
                    todo |= more
                assert seen == live
            checked += 1
    cert = []
    for i,m in enumerate(a):
        assert not (D[i].bit_count()==rev[i].bit_count()==k)
        for j in bits(m ^ (1 << p[i])):
            I = witness(a,t,i,j,k)
            assert I
            U = 0
            for x in bits(I): U |= D[x]
            h = pinv[j]
            S = U & ~I & ~(1 << h)
            assert S.bit_count()==k-1 and not (I >> h & 1)
            assert [(x,y) for x in bits(I) for y in bits(D[x] & ~I & ~S)] == [(i,h)]
            cert.append((i,j,I))
    print("HIT k,n,m,deletions",k,n,len(cert),checked,
          "matrix row masks",a,"matching",p,"(row,col,tight row mask)",cert,flush=True)

for k in (3,4):
    overall = [None,None]
    for mode in range(3):
        hist = Counter()
        for seed in range(160):
            a,t,plants = thin(k,seed,mode)
            ans = optimize(a,t,plants,k)
            if ans[0] is None:
                hist["no matching"] += 1
                continue
            hist[ans[0][0]] += 1
            for v,(key,p) in enumerate(ans):
                rec = (key,mode,seed,tuple(a),p)
                if overall[v] is None or rec < overall[v]: overall[v] = rec
            if ans[0][0] == (0,0):
                certify(a,t,ans[0][1],k)
                raise SystemExit
        print("k,mode",k,mode,"minimality-first (unmatched unmarked,low-low) histogram",
              sorted(hist.items(),key=str),flush=True)
    print("k",k,"best in both objective orders:",overall,flush=True)
```
