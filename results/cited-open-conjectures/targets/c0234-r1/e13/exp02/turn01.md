```python
import time
from itertools import combinations
from threading import Timer

import numpy as np
from pysat.solvers import Glucose4

start = time.monotonic()
n = 29
M = (1 << n) - 1
mul = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
inv = (None,1,3,2)

# Unrestricted Jordan-chain CNF, apart from the two justified color pins.
clauses = []
nv = 0
def var():
    global nv
    nv += 1
    return nv

def xor(a,b,c):
    clauses.extend(([a,b,-c], [-a,-b,-c], [a,-b,c], [-a,b,c]))

sel = [[var() for _ in range(3)] for i in range(n)]
Y = [[(var(),var()) for i in range(n)] for j in range(n)]
aux = {}
for i,s in enumerate(sel):
    clauses.append(s)
    clauses.extend([-a,-b] for a,b in combinations(s,2))
    a,b = Y[0][i]
    clauses.extend(([a],[-b]))
clauses.extend(([sel[0][0]], [sel[1][1]]))
for j in range(n-1):
    for i in range(n):
        a,b = Y[j][i]
        c,u,v = (var() for _ in range(3))
        aux[j,i] = c,u,v
        xor(a,b,c)
        for t,h in enumerate((u,v)):
            xor(Y[j+1][(i-1)%n][t], Y[j+1][(i+1)%n][t], h)
        for s,(f,g) in zip(sel[i], ((a,b),(b,c),(c,a))):
            for h,z in ((u,f),(v,g)):
                clauses.extend(([-s,-h,z],[-s,h,-z]))

def solve(phases, seconds, budget):
    with Glucose4(bootstrap_with=clauses, with_proof=True) as S:
        if phases:
            S.set_phases(phases)
        S.conf_budget(budget)
        timer = Timer(seconds, S.interrupt)
        timer.start()
        try:
            ans = S.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("SAT status:", ans, "stats:", S.accum_stats(), flush=True)
        if ans is False:
            proof = S.get_proof()
            print("UNVERIFIED UNSAT proof lines:", len(proof), flush=True)
            raise SystemExit
        return set(S.get_model()) if ans is True else None

print("variables, clauses:", nv,len(clauses), flush=True)
model = solve([], 12, 4000)

if model is None:
    # Generate SAT phase hints by screening consecutive base-3 color words.
    # This order eventually visits every normalized word. It adds NO clauses.
    # Bit j stores site 2j mod 29. Integrating Hx=r becomes a prefix XOR
    # after rotation by 15; bit 28 tests consistency in each field plane.
    um = np.uint32(M)
    high = np.uint32(1 << 28)
    def integrate(r):
        r = ((r << 15) & um) | (r >> 14)
        for s in (1,2,4,8,16):
            r ^= r << s
        return r & um

    def decode(z):
        d = [1,2]
        for i in range(2,n):
            z,t = divmod(z,3)
            d.append(1+t)
        return d

    best_depth, best_id, base = -1, 0, 0
    block = 32768
    while time.monotonic()-start < 160 and best_depth < 28:
        idx = np.arange(base,base+block,dtype=np.uint64)
        z = idx.copy()
        p1 = np.uint32(1 << 15)
        A = np.full(block,um ^ p1,dtype=np.uint32)
        B = np.full(block,p1,dtype=np.uint32)
        for i in range(2,n):
            z,t = np.divmod(z,3)
            p = np.uint32(1 << ((15*i)%n))
            A ^= (t == 1).astype(np.uint32)*p
            B |= (t != 0).astype(np.uint32)*p
            if not z[-1]:
                break
        a = np.full(block,um,dtype=np.uint32)
        b = np.zeros(block,dtype=np.uint32)
        for depth in range(1,29):
            x = integrate((A & a) ^ (B & b))
            y = integrate((A & b) ^ (B & (a ^ b)))
            good = ((x | y) & high) == 0
            if not good.any():
                break
            idx,A,B,a,b = idx[good],A[good],B[good],x[good],y[good]
            if depth > best_depth:
                best_depth,best_id = depth,int(idx[0])
        base += block
    d = decode(best_id)
    print("phase screening: words, deepest chain steps, word ID, d:",
          base,best_depth,best_id,d,flush=True)

    # Reconstruct the hinted chain by scalar field arithmetic, independently
    # of the packed implementation. Even an incomplete hint is not a pin.
    rows = [[1]*n]
    for j in range(28):
        r = [mul[v][w] for v,w in zip(d,rows[-1])]
        x = [0]*n
        t = 0
        for s in range(n):
            t ^= r[(2*s-1)%n]
            x[(2*s)%n] = t
        if t:
            break
        assert all(x[(i-1)%n]^x[(i+1)%n] == r[i] for i in range(n))
        rows.append(x)
    assert len(rows)-1 == best_depth
    phases = []
    def hint(v,bit):
        phases.append(v if bit else -v)
    for i in range(n):
        for f,v in enumerate(sel[i],1):
            hint(v,d[i]==f)
    for j,row in enumerate(rows):
        for i,w in enumerate(row):
            a,b = Y[j][i]
            hint(a,w&1)
            hint(b,w&2)
            if j < 28:
                c,u,v = aux[j,i]
                h = mul[d[i]][w]
                hint(c,(w&1)^(w>>1))
                hint(u,h&1)
                hint(v,h&2)
    model = solve(phases, max(2,270-(time.monotonic()-start)), 300000)

if model is not None:
    d = [next(f for f,v in enumerate(s,1) if v in model) for s in sel]
    rows = [[int(a in model)+2*int(b in model) for a,b in row] for row in Y]
    assert rows[0] == [1]*n
    assert all(rows[j+1][(i-1)%n]^rows[j+1][(i+1)%n] == mul[d[i]][rows[j][i]]
               for j in range(28) for i in range(n))
    e = [inv[mul[d[i]][d[(i+1)%n]]] for i in range(n)]

    def path(edges):
        a,b = [1],[1]
        for w in edges:
            c = b+[0]
            for j,v in enumerate(a):
                c[j+1] ^= mul[w][v]
            a,b = b,c
        return b

    sums = path(e[:-1])
    for j,v in enumerate(path(e[1:-2])):
        sums[j+1] ^= mul[e[-1]][v]
    assert sums[0] == 1 and not any(sums[1:])

    left,right = [0]*55,[0]*55
    vertices = []
    residuals = 0
    for t,h in enumerate(d+d):
        side = t%2
        v,other = (right,left) if side else (left,right)
        vertices.append((side,tuple(v)))
        v[0] ^= h
        for i in range(2,55):
            rhs = mul[right[0]][left[i-2]] if i%4 in (2,3) else mul[left[0]][right[i-2]]
            v[i] = rhs ^ other[i]
            if i==2 and side==0:
                v[1] = v[2]
        assert left[1]==left[2] and right[1]==0
        for i in range(2,55):
            rhs = mul[right[0]][left[i-2]] if i%4 in (2,3) else mul[left[0]][right[i-2]]
            assert left[i]^right[i] == rhs
            residuals += 1
    backs = sum(v==vertices[(i-2)%58] for i,v in enumerate(vertices))
    assert not any(left+right) and len(set(vertices))==58 and backs==0
    print("d =",d,"\ne =",e,"\nmatching sums S1..S14 =",sums[1:15])
    print("word = d twice; closed:",True,"distinct vertices:",len(set(vertices)),
          "cyclic backtracks:",backs,"zero incidence residuals:",residuals)
```
