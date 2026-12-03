```python
from threading import Timer
from time import monotonic
from pysat.solvers import Glucose4

start = monotonic()

def certificate(b, d, L, U):
    t, a = (2*b-1)*d-1, 2*b*d
    assert len(L) == len(U) == t
    n = b*t

    def red(i, j):
        p, x = divmod(i, t)
        q, y = divmod(j, t)
        if p == q: return True
        if (p, q) == (0, b-1): return U[y]-L[x] >= (b-3)*d
        if q != p+1: return False
        if p == 0: return y < L[x]
        if q == b-1: return x > U[y]
        return y-x < d

    R = [[i < j and red(i,j) for j in range(n)] for i in range(n)]
    # An increasing blue b-tuple must visit every block exactly once.
    blue = 0
    for x in range(t):
        ways = [int(x == i) for i in range(t)]
        for p in range(b-1):
            ways = [sum(w for i,w in enumerate(ways)
                        if not R[p*t+i][(p+1)*t+j]) for j in range(t)]
        blue += sum(w for j,w in enumerate(ways) if not R[x][(b-1)*t+j])

    F = [[1]*n for _ in range(n)]
    G = [[1]*n for _ in range(n)]
    counts = {}
    for m in range(2, a+2):
        H = [[0]*n for _ in range(n)]
        J = [[0]*n for _ in range(n)]
        for w in range(m-1,n):
            for i in range(n-w):
                j = i+w
                H[i][j] = H[i][j-1] + R[i][j]*G[i+1][j]
                J[i][j] = J[i+1][j] + R[i][j]*F[i][j-1]
        if m >= a-1:
            counts[m] = sum(row[-1] for row in H), sum(J[0])
        F,G = H,J
    return counts, blue

# Concentrate the failures in one vertex subset instead of two disjoint cliques.
for b in (5,6,7,8,10):
    t = 2*b-2
    L = [0,b+1]*(b-2)+[0,0]
    U = [t-1-v for v in reversed(L)]
    counts, blue = certificate(b,1,L,U)
    low = [i for i in range(t) if L[i] == 0]
    clique = sorted(low + [b*t-1-i for i in low])
    print("two-level profile", (2*b,b), "red counts", counts, "blue", blue,
          "red clique", clique, flush=True)

def probe(b, d, mode, budget):
    # 'single': at most one low-start copy and no high-start copy.
    # Reflection makes this exhaustive for at most one oriented embedding.
    # 'ordered': no high-start copy. 'zero': no copy of either orientation.
    t, a = (2*b-1)*d-1, 2*b*d
    n, shift = 4*t, (b-3)*d
    one = mode == "single"
    nv = 0

    def var():
        nonlocal nv
        nv += 1
        return nv

    def neg(p):
        return not p if type(p) is bool else -p

    with Glucose4() as sat:
        def clause(*ps):
            if not any(p is True for p in ps):
                sat.add_clause([p for p in ps if p is not False])

        l, v, c = ([[var() for _ in range(t)] for _ in range(t)]
                   for _ in range(3))
        for x in range(t):
            for k in range(t-1):
                clause(-l[x][k+1], l[x][k])
                clause(-v[x][k], v[x][k+1])
            for z in range(t):
                for k in range(t-shift):
                    clause(l[x][k], v[z][k+shift], c[x][z])

        def red(i,j):
            p,x = divmod(i,t)
            q,y = divmod(j,t)
            if p==q: return True
            if (p,q)==(0,1): return l[x][y]
            if (p,q)==(2,3): return v[y][x]
            if (p,q)==(0,3): return c[x][y]
            return False

        E = [[red(i,j) if i<j else False for j in range(n)] for i in range(n)]
        def layer(fill):
            return [[[fill]*n for _ in range(n)] for _ in range(2)]

        # DP counts are truncated at 1 or 2. Skip/take branches are
        # disjoint because they omit/use the opposite extreme vertex.
        prev = layer(True)
        prev2 = layer(False) if one else None
        for m in range(2,a+1):
            cur = layer(False)
            cur2 = layer(False) if one else None
            for w in range(m-1,n):
                for i in range(n-w):
                    j = i+w
                    edge = E[i][j]
                    for s in (0,1):
                        inblock = min(w+1, j%t+1 if s else t-i%t)
                        banned = m == a and (s == 1 or mode == "zero")
                        z = False if banned else True if inblock >= m else var()
                        cur[s][i][j] = z
                        skip = cur[s][i+s][j-1+s]
                        take = prev[1-s][i+1-s][j-s]
                        if z is not True:
                            clause(neg(skip),z)
                            clause(neg(edge),neg(take),z)
                        if one:
                            z2 = False if m == a else True if inblock > m else var()
                            cur2[s][i][j] = z2
                            if z2 is not True:
                                clause(neg(cur2[s][i+s][j-1+s]),z2)
                                clause(neg(edge),neg(prev2[1-s][i+1-s][j-s]),z2)
                                clause(neg(skip),neg(edge),neg(take),z2)
            prev, prev2 = cur, cur2
        if one:
            seen = False
            for i in range(n-a+1):
                p = prev[0][i][n-1]
                clause(neg(seen),neg(p))
                new = var()
                clause(neg(seen),new)
                clause(neg(p),new)
                seen = new

        left = min(budget, 273-(monotonic()-start))
        if left <= 0: return
        timer = Timer(left,sat.interrupt)
        timer.daemon = True
        timer.start()
        try:
            ans = sat.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print((b,d),mode,{False:"UNSAT",True:"SAT",None:"timeout"}[ans],flush=True)
        if ans is True:
            pos = set(k for k in sat.get_model() if k>0)
            L = [sum(k in pos for k in row) for row in l]
            U = [t-1-sum(k in pos for k in row) for row in v]
            counts, blue = certificate(b,d,L,U)
            print("L",L,"U",U,"full red counts",counts,"blue",blue,flush=True)
            assert blue == 0 and counts[a][1] == 0
            assert mode == "ordered" or sum(counts[a]) <= int(one)
            return sum(counts[a]) == 0

for b,d,mode,budget in [(5,1,"single",35),(5,1,"ordered",15),
                         (5,3,"zero",85),(7,2,"zero",55),
                         (6,1,"single",30),(5,4,"zero",45)]:
    if monotonic()-start > 247: break
    if probe(b,d,mode,budget):
        print("COUNTEREXAMPLE", (2*b*d,b), "n", b*((2*b-1)*d-1), flush=True)
        break
```
