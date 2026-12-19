```python
from itertools import combinations, product
from collections import Counter
from math import comb, gcd

K = 55
classes = (1, -1, 2, 3, 4)  # 1, -1, i, j, ij
left = {
    1: (1, 2, 3, 4), -1: (-1, -2, -3, -4),
    2: (2, -1, 4, -3), 3: (3, -4, -1, 2), 4: (4, 3, -2, -1),
}
signs = ((1, 1), (-1, 1), (1, -1), (-1, -1))

def cycles(g):
    seen = set()
    out = []
    for x in (1, -1, 2, -2, 3, -3, 4, -4):
        if x not in seen:
            C = []
            y = x
            while y not in seen:
                C.append(y)
                seen.add(y)
                y = left[g][abs(y)-1] * (1 if y > 0 else -1)
            assert y == x
            out.append(C)
    return out

def det(u, v):
    return u[0]*v[1] - u[1]*v[0]

def fixed_numerator(s, t, g):
    # Invariant real lifts are cycle-constant, with coordinates y_C.
    # Such a lift represents an element of ker_L(g-I) exactly when
    # y_C + r_x.u is integral for every x in C and a common real pair u.
    # This criterion uses the saturated quotient, not the orbit-sum monoid.
    a, b = signs[abs(g)-1]
    Cs = cycles(g)
    h = len(Cs[0])
    rows = []
    for layer in (0, 1):
        for C in Cs:
            assert len(C) == h
            rows.append([(signs[abs(x)-1][0] * (s if layer else 1),
                          signs[abs(x)-1][1] * (t if layer else 1)) for x in C])
    n = len(rows)
    base = [C[0] for C in rows]
    diffs = {(x-u, y-v) for C, (u, v) in zip(rows, base) for x, y in C}
    diffs.discard((0, 0))
    keep = [j for j, c in enumerate((a, b)) if c == 1]
    R = [tuple(row[j] for j in keep) for row in base]
    e = len(keep)
    rank = n-e
    p = [257**j for j in range(n)]
    sat_index = 1 + int((s-t) % 2 == 0)
    hist = Counter()

    # Gale triangulation: the missing rows J span a positive cone
    # containing the generic target 1 (rank one) or (1,43) (rank two).
    for J in combinations(range(n), e):
        B = [i for i in range(n) if i not in J]
        if e == 2:
            u, v = (R[j] for j in J)
            d = det(u, v)
            target = (1, 43)
            if not d or det(target, v)*d <= 0 or det(u, target)*d <= 0:
                continue
            disp = [(p[i]*d - det(R[i], v)*p[J[0]]
                     - det(u, R[i])*p[J[1]])*d for i in B]
        elif e == 1:
            d = R[J[0]][0]
            if d <= 0:
                continue
            disp = [p[i]*d - R[i][0]*p[J[0]] for i in B]
        else:
            disp = [p[i] for i in B]
        assert all(disp)

        # y_J=0 fixes the invariant relation freedom. The remaining
        # congruences on u mod Z^2 give all box points of this simplex.
        equations = diffs | {base[j] for j in J}
        minors = [abs(det(u, v)) for u, v in combinations(equations, 2) if det(u, v)]
        den = min(minors)  # Cramer's rule: den*u is integral.
        boxes = set()
        solutions = 0
        for z, w in product(range(den), repeat=2):
            if any((u*z+v*w) % den for u, v in equations):
                continue
            solutions += 1
            boxes.add(tuple((-base[i][0]*z-base[i][1]*w) % den for i in B))
        assert solutions == gcd(*minors) == len(boxes)*sat_index

        # Allocate shared facets by translating infinitesimally toward p.
        # Negative displacement makes that coordinate's interval (0,1].
        for box in boxes:
            total = h*sum(x if x or delta > 0 else den for x, delta in zip(box, disp))
            assert total % den == 0
            hist[total//den] += 1
    assert hist[0] == 1
    return h, rank, hist  # Ehr_g(q) = hist(q)/(1-q^h)^rank

def multiply(A, B):
    out = [0]*(len(A)+len(B)-1)
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            out[i+j] += a*b
    while len(out) > 1 and not out[-1]:
        out.pop()
    return out

def binomial_power(step, r):
    A = [0]*(step*r+1)
    for j in range(r+1):
        A[step*j] = (-1)**j*comb(r, j)
    return A

def determinant(g, h):
    A = binomial_power(h, 16//h)
    for c in signs[abs(g)-1]:
        B = []
        for x in A[:-1]:
            B.append(x + (c*B[-1] if B else 0))
        assert multiply(B, [1, -c]) == A
        A = B
    assert len(A) == 15
    return A

for s, t in combinations(range(1, 5), 2):
    Fs, Ts, cert = [], [], []
    for g in classes:
        h, r, H = fixed_numerator(s, t, g)
        D = determinant(g, h)
        F = [sum(v*comb((m-j)//h+r-1, r-1) for j, v in H.items()
                 if j <= m and (m-j) % h == 0) for m in range(K+1)]
        T = [sum(D[l]*F[k-4*l] for l in range(min(14, k//4)+1)) for k in range(K+1)]
        # Exact polynomial identity also verifies every coefficient above 55 vanishes.
        D4 = [D[j//4] if j % 4 == 0 else 0 for j in range(57)]
        assert multiply(T, binomial_power(h, r)) == multiply(D4, [H[j] for j in range(max(H)+1)])
        Fs.append(F)
        Ts.append(T)
        cert.append(sorted(H.items()))

    mult = []
    for k in range(K+1):
        A, Z, I, J, U = [T[k] for T in Ts]
        nums = [A+Z+2*(x*I+y*J+x*y*U) for x, y in signs] + [2*(A-Z)]
        assert all(v % 8 == 0 for v in nums)
        row = tuple(v//8 for v in nums)
        assert sum(row[:4])+2*row[4] == A
        mult.append(row)
    degree = max(k for k, row in enumerate(mult) if any(row))
    neg = [(k, chi, v) for k, row in enumerate(mult) for chi, v in enumerate(row) if v < 0]
    print("PAIR", (s,t), "degree", degree, "positive/zero/negative",
          tuple(sum((v>0)-(v<0) == c for row in mult for v in row) for c in (1,0,-1)))
    print("min by irrep for 5 <= k <= degree-4:",
          tuple(min(row[i] for row in mult[5:degree-3]) for i in range(5)))
    print("degree 5: F, T, multiplicities", [F[5] for F in Fs], [T[5] for T in Ts], mult[5])
    print("box numerators in class order:", cert)
    for k, chi, v in neg:
        print("NEGATIVE", (s,t,k,chi,v), "T", [T[k] for T in Ts],
              "fixed counts by class at k-4l", [F[k::-4] for F in Fs])
```
