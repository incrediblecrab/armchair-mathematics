```python
from itertools import combinations
from collections import Counter
import numpy as np

def test(n):
    e = tuple(range(1, n + 1))
    # Right reflections: swap positions i,j, either preserving or negating both signs.
    T = [(i, j, s) for i, j in combinations(range(n), 2) for s in (1, -1)]
    S = [T.index((0, 1, -1))] + [T.index((i, i+1, 1)) for i in range(n-1)]

    def mul(u, a):
        i, j, s = T[a]
        v = list(u)
        v[i], v[j] = s*u[j], s*u[i]
        return tuple(v)

    # Simple-generator BFS computes Coxeter lengths independently of the tail model.
    W, index, length = [e], {e: 0}, [0]
    for i, u in enumerate(W):
        for a in S:
            v = mul(u, a)
            if v not in index:
                index[v] = len(W)
                W.append(v)
                length.append(length[i] + 1)
    L = np.array(length, dtype=np.int16)
    E = np.array([[index[mul(u, a)] for a in range(len(T))] for u in W], dtype=np.int32)
    X = np.array(W, dtype=np.int16)
    up = L[E] > L[:, None]
    desc = (L[E[:, S]] < L[:, None]).astype(np.int32) @ (1 << np.arange(n))
    w0 = index[tuple(-v for v in e)]
    assert L[w0] == len(T)

    for m in range(2, n-1):
        w = w0
        for a in (S[m], S[m+1], S[m]):
            w = E[w, a]
        # All subword products of one reduced expression, not a tail-based membership test.
        v, revword = w, []
        while v:
            a = next(a for a in S if L[E[v,a]] < L[v])
            revword.append(a)
            v = E[v,a]
        I = np.zeros(len(W), dtype=bool)
        I[0] = True
        for a in reversed(revword):
            I |= I[E[:, a]]
        assert L[w] == len(T)-3
        d = I[E].sum(axis=1)
        q = d - L[w]

        U, V, k = X[:,m+1:], X[:,m:], n-m-1
        A = (U <= -(m+1)).all(axis=1)
        A1 = (V <= -(m+2)).sum(axis=1) == k
        f, g, c = (r[E].sum(axis=1) for r in (A, A1, A & A1))
        F = k + (np.sign(U)*(abs(U)>m)).sum(axis=1)
        G = k + (np.sign(V)*(abs(V)>m+1)).sum(axis=1)
        zero = I & (q == 0)
        def first(mask):
            ids = np.flatnonzero(mask)
            return W[ids[0]] if len(ids) else None

        print("\n(n,m) =", (n,m), "w =", W[w], "length =", L[w],
              "|I| =", int(I.sum()), "defect histogram =", sorted(Counter(q[I].tolist()).items()))
        print("first disagreement: excluded regions, defect formula, zero iff (2,2),",
              "f=2 iff F=1, g=2 iff G=1:",
              first((~I) != (A | A1)), first(I & (q != 3-f-g+c)),
              first(I & ((q==0) != ((f==2)&(g==2)))),
              first(I & ((f==2) != (F==1))), first(I & ((g==2) != (G==1))))
        print("(f,g,c):multiplicity =", sorted(Counter(zip(f[I].tolist(),g[I].tolist(),c[I].tolist())).items()))
        print("upward reflection edges increasing F or G (whole group) =",
              int((up & ((F[E]>F[:,None]) | (G[E]>G[:,None]))).sum()))

        # Independently find any positive witness via transitive closure of Bruhat covers.
        witness = np.where(I & (q>0), np.arange(len(W)), -1)
        for h in range(int(L[w])-1, -1, -1):
            ids = np.flatnonzero(I & (L==h) & (witness<0))
            nbr = E[ids]
            via = np.where(L[nbr]==h+1, witness[nbr], -1)
            witness[ids] = via.max(axis=1)
        need = np.flatnonzero(zero & (witness>=0))
        print("zero bottoms with positive witness =", len(need))
        for x in need:
            C = desc[x] & desc[w]
            nbr = E[x,up[x] & I[E[x]]]
            maximal = nbr[(desc[nbr] & C)==C]
            if not np.any(q[maximal]>0):
                z = witness[x]
                print("COUNTEREXAMPLE: J (0 is fork) =", [j for j in range(n) if C & (1<<j)],
                      "x,w,z with (length,degree) =", [(W[i],int(L[i]),int(d[i])) for i in (x,w,z)],
                      "all literal maximal upward neighbors with degree =", [(W[i],int(d[i])) for i in maximal])
                break
        if n==6 and m==3 and np.any(zero & (c==1)):
            x = np.flatnonzero(zero & (c==1))[0]
            print("overlap example: x =", W[x], "length,degree =", (int(L[x]),int(d[x])),
                  "excluded right reflection labels (1-based i,j,sign; A,A') =",
                  [(i+1,j+1,s,bool(A[v]),bool(A1[v])) for (i,j,s),v in zip(T,E[x]) if not I[v]])

for n in (4,6):
    test(n)
```
