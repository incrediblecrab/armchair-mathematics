```python
import itertools
import math
from collections import Counter
import numpy as np

def search(n):
    E = np.eye(n, dtype=np.int64)
    C = 2 * E
    for i, j in [(k, k+1) for k in range(n-2)] + [(2, n-1)]:
        C[i,j] = C[j,i] = -1

    # Work with u=w0*x: maximal x corresponds to minimal u, and order reverses.
    roots = {tuple(v) for v in E}
    todo = list(roots)
    while todo:
        a = np.array(todo.pop())
        for k in np.flatnonzero(C @ a < 0):
            b = a.copy()
            b[k] -= C[k] @ a
            b = tuple(b)
            if b not in roots:
                roots.add(b)
                todo.append(b)
    R = np.array(sorted(roots))
    N = len(R)
    assert N == {6:36, 7:63, 8:120}[n]
    F = R @ C
    # T[a] acts on columns of fundamental-weight coordinates.
    T = E[None,:,:] - F[:,:,None] * R[:,None,:]
    S = [T[np.flatnonzero(np.all(R == e, axis=1))[0]] for e in E]
    H = R.sum(axis=0)
    assert np.all(H @ C == 2)
    reflected_height = H @ T

    def dominant(v):
        v = v.copy()
        word = []
        while v.min() < 0:
            k = int(v.argmin())
            word.append(k)
            v -= v[k] * C[k]
        return v, tuple(word)

    def word1(word):
        return ''.join(str(k+1) for k in word) or 'e'

    def order(omitted):
        # Weyl group order from positive-root heights in the retained diagram.
        rr = R if not omitted else R[np.all(R[:,list(omitted)] == 0, axis=1)]
        hs = list(map(int, rr.sum(axis=1)))
        a, b = math.prod(h+1 for h in hs), math.prod(hs)
        assert a % b == 0
        return a // b

    assert order(()) == {6:51840, 7:2903040, 8:696729600}[n]

    # shell[k][a,t] describes t*a*lambda_k:
    # -2 = lambda_k (outside the ideal); -1 = no reflection hits lambda_k;
    # otherwise the entry is the unique hitting reflection.
    images, shell = [], []
    for k in range(n):
        im = T @ E[k]
        moves = {v.tobytes(): a for a,v in enumerate(im) if R[a,k]}
        assert len(moves) == np.count_nonzero(R[:,k])
        moves[E[k].tobytes()] = -2
        shell.append(np.array([[moves.get(y.tobytes(), -1) for y in T @ v]
                               for v in im]))
        images.append(im)

    scalar = F @ R.T
    totals = Counter()
    certified = False
    print("E", n, " columns: ij | maximal starts in ideal | zero | decisive |"
          " no detector | unique detector | only noncover detectors | lost some detectors",
          flush=True)
    for i,j in itertools.combinations(range(n), 2):
        if C[i,j]:
            continue
        K = [k for k in range(n) if k not in (i,j)]
        source = E[i] + E[j]
        vertices = {}
        # Require the proposed two images to preserve the mutual inner product.
        ai, aj = R[:,i,None], R[:,j,None]
        bi, bj = R[None,:,i], R[None,:,j]
        valid = (ai*bj != 0) & (ai*bj*scalar == ai*aj + bi*bj)
        np.fill_diagonal(valid, False)
        for a,b in zip(*np.nonzero(valid)):
            p, q = images[i][a], images[j][b]
            dom, word = dominant(p+q)
            if not np.array_equal(dom, source):
                continue
            U = E.copy()
            for k in word:
                U = U @ S[k]
            if not (np.array_equal(U[:,i], p) and np.array_equal(U[:,j], q)):
                continue
            assert np.all(H @ U @ C[:,K] > 0)
            assert np.count_nonzero(R @ U.sum(axis=1) < 0) == len(word)
            vertices[int(a),int(b)] = (word, U)

        size = (order(()) - order((i,)) - order((j,))) // order((i,j)) + 1
        assert vertices and min(len(wd) for wd,U in vertices.values()) == 2
        parent, bad = {}, []
        single = noncover = lost = 0
        for key in sorted(vertices, key=lambda k:len(vertices[k][0])):
            a,b = key
            word,U = vertices[key]
            p,q = shell[i][a], shell[j][b]
            inside = (p != -2) & (q != -2)
            defect = 2 - (p >= 0).astype(int) - (q >= 0).astype(int) + ((p == q) & (p >= 0))
            downward = R @ U.sum(axis=1) < 0
            minimal = np.all(reflected_height @ (U @ C[:,K]) > 0, axis=1)
            eligible = inside & downward & minimal
            full_det = inside & downward & (defect > 0)
            direct = np.flatnonzero(full_det & minimal)
            via = None
            for t in np.flatnonzero(eligible & (defect == 0)):
                child = int(p[t]), int(q[t])
                child_length = len(vertices[child][0])
                assert child_length < len(word)
                if child_length + 1 == len(word) and child in parent:
                    via = (int(t), child)
            if len(direct):
                parent[key] = (int(direct[0]), None)
                single += len(direct) == 1
                lost += bool(np.any(full_det & ~minimal))
                V = T[direct] @ U.sum(axis=1)
                lengths = np.count_nonzero(V @ R.T < 0, axis=1)
                noncover += not np.any(lengths == len(word)-1)
            elif via is not None:
                parent[key] = via
                bad.append(key)

        counts = dict(tops=1, maximal=size, zero=len(vertices), decisive=len(parent),
                      bad=len(bad), single=int(single), noncover=int(noncover), lost=int(lost))
        totals.update(counts)
        print(f"{i+1}{j+1}", *(counts[k] for k in
              ("maximal","zero","decisive","bad","single","noncover","lost")), flush=True)

        if bad and not certified:
            # Independent certificate: test ideal membership by simple-letter
            # support in a reduced word, and count every reflection directly.
            def reduced(A):
                dom, wd = dominant(A.sum(axis=1))
                assert np.all(dom == 1)
                return wd
            def in_ideal(A):
                wd = reduced(A)
                return i in wd and j in wd
            def degree(A):
                return sum(in_ideal(B) for B in T @ A)

            start = bad[0]
            key = start
            U = vertices[start][1]
            Z = U
            path = []
            while True:
                t, child = parent[key]
                Z = T[t] @ Z
                path.append(tuple(map(int, R[t])))
                if child is None:
                    break
                assert np.array_equal(Z, vertices[child][1])
                key = child
            dx, dz = degree(U), degree(Z)
            assert in_ideal(U) and in_ideal(Z) and dx == N-2 < dz
            neighbors = []
            for t,Y in enumerate(T @ U):
                if (len(reduced(Y)) < len(reduced(U)) and in_ideal(Y)
                        and np.all(H @ Y @ C[:,K] > 0)):
                    dy = degree(Y)
                    assert dy == N-2
                    neighbors.append((tuple(map(int,R[t])), word1(reduced(Y)), dy))
            print("CERTIFICATE: all words below denote w0 times the displayed word;"
                  " path roots act on the displayed word before multiplying by w0.")
            print("E, omissions, top length:", n, (i+1,j+1), N-2)
            print("x, degree; z, degree:", word1(reduced(U)), dx, word1(reduced(Z)), dz)
            print("upward path roots:", path)
            print("all eligible neighbors (root, word, full degree):", neighbors, flush=True)
            certified = True
    print("TYPE TOTAL", n, dict(totals), flush=True)
    return totals

grand = Counter()
for rank in (6,7,8):
    grand.update(search(rank))
print("GRAND TOTAL", dict(grand))
```
