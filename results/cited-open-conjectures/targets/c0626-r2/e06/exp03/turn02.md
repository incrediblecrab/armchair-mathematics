```python
from math import comb

def square_coefficient(A, t):
    m = len(A) - 1
    if not 0 <= t <= 2*m:
        return 0
    pairs = sum(A[h]*A[t-h] for h in range(max(0, t-m), (t+1)//2))
    return 2*pairs + (0 if t % 2 else A[t//2]**2)

def test(q):
    B = [comb(q-1, i) for i in range(q)]
    X = [[(-u-v) % q for v in range(q)] for u in range(q)]
    lengths = (q, 6*q)
    indexed = {L: [0]*7 for L in lengths}
    profiles = {L: [0]*7 for L in lengths}

    for b in range(q):
        # Cache the v-dependent part of each path a,u,v,b for all a.
        tail = [[(v+X[u][v]+X[v][b], B[v]*B[X[u][v]]*B[X[v][b]])
                 for v in range(q)] for u in range(q)]
        for a in range(b+1):
            H = [0]*(5*(q-1)+1)
            C = [0]*len(H)
            for u, row in enumerate(tail):
                i = X[a][u]
                start, factor = u+i, B[u]*B[i]
                for h, w in row:
                    j = start+h
                    H[j] += factor*w
                    C[j] += 1
            assert sum(C) == q*q
            orientations = 1 if a == b else 2
            factor = orientations*B[a]*B[b]
            for L in lengths:
                for s in range(7):
                    t = L-s-a-b
                    indexed[L][s] += factor*comb(6,s)*square_coefficient(H,t)
                    profiles[L][s] += orientations*square_coefficient(C,t)

    assert sum(indexed[q]) == sum(profiles[q]) == 0
    assert indexed[6*q][6] >= (q-1)**12
    return sum(indexed[6*q]), profiles[6*q]

known = 34911324126542730393390516848752020620497992130842303434610802062382080
for q in (25, 125):
    n, p = test(q)
    if q == 25:
        assert n == known
    print("q, D, critical length, minimum sites:", q, 6*q-5, 12*q-6,
          (12*q-6 + q-2)//(q-1))
    print("N_q = 0; N_6q =", n)
    print("6q profiles by zero picks:", p, "total:", sum(p))
    print("all-ones edge profile alone:", (q-1)**12, flush=True)
```
