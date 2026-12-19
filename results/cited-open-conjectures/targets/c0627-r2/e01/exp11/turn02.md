```python
from itertools import product
from math import comb

# Explicit private-coordinate instance. Shared coordinates e_i form a 3-cycle;
# f_i occurs only at site i. Superscripts in brackets denote multiplicities.
# A_i = (c_i e_i)^[q-1] f_i^[q-1] (f_i+c_i e_i)
# B_i = e_i^[q-1] e_(i+1)^[q-1] (e_i+e_(i+1))
q, m = 27, 3
r = 2*m
N, D = r*(2*q-1), r*q
W = N+1
mask = (1 << W)-1
C = [comb(q-1,j) for j in range(q)]

def site(c):
    M = [[0]*q for _ in range(q)]
    choices = [[{} for _ in range(q)] for _ in range(q)]
    for s, F, x, y, h in product(range(q), range(2), range(q), range(q), range(2)):
        # F selects none or all q private carriers, the only private zero sums.
        a = -(c*(s+F) + x+h) % q
        b = (y+h) % q
        d = s+q*F+x+y+h
        M[a][b] += (C[s]*C[x]*C[y]) << (W*d)
        choices[a][b].setdefault(d,(s,F,x,y,h))
    # After private elimination: q-1 unrestricted A terms, two carrier
    # selections, and 2q-1 unrestricted B terms.
    assert sum(z % mask for row in M for z in row) == 1 << (3*q-1)
    return M, choices

data = {c:site(c) for c in (1,2)}

def multiply(A,B):
    cols = list(zip(*B))
    return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in A]

def coefficient(A,B):
    tr = sum(A[a][b]*B[b][a] for a in range(q) for b in range(q))
    return (tr >> (W*D)) & mask

def witness(word):
    L,R,T = (data[c][1] for c in word)
    for a,b,g in product(range(q), repeat=3):
        for d,p in L[a][b].items():
            for e,v in R[b][g].items():
                w = T[g][a].get(D-d-e)
                if w is None:
                    continue
                conf = (p,v,w)
                total = [0]*m
                size = 0
                for i,(s,F,x,y,h) in enumerate(conf):
                    total[i] += word[i]*(s+F)+x+h
                    total[(i+1)%m] += y+h
                    size += s+q*F+x+y+h
                assert size == D and all(z%q == 0 for z in total)
                return (a,b,g),conf,total
    return None

print("private cycle: q,r,N,target", q,r,N,D, flush=True)
for t in range(4):
    # For 3 sites, words of the same Hamming weight are cyclic rotations.
    word = (1,)*(3-t)+(2,)*t
    # Rotate to make the repeated letter first; only two matrix squares needed.
    rep,single = (1,word[-1]) if t <= 1 else (2,word[0])
    if t in (0,2):
        square = multiply(data[rep][0], data[rep][0])
    n = coefficient(square,data[single][0])
    w = witness(word)
    assert (w is not None) == bool(n)
    # Taking q terms in EVERY factor gives shared coordinate-sum
    # sum(c_i+h_i), strictly between 0 and q.
    assert 0 < sum(word) <= sum(word)+m < q
    print("word,orbit size,indexed count,witness(boundaries; (s,F,x,y,h); shared sums):",
          word,comb(m,t),n,w, flush=True)
```
