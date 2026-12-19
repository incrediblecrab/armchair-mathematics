#!/usr/bin/env python3
"""CNF encodings for the single green test x + y + (k-2)z = t (arXiv:2612.27463v1, final question). Standard library only.

  suff(k, N) = base(k, N): colorings of [N] with red and blue sum-free and no green solution of x + y + (k-2)z = t.
      UNSAT at N = S(3;2,2,k) means the single test is sufficient (gives the correct threshold).
  ext(k) = ksum_clauses(k, S - 1, base(k, S - 1)): those colorings of [S - 1] in which, in addition, some sum of k green
      integers (repetition allowed) is green, i.e. passing colorings that are not valid. UNSAT means the single test
      preserves the extremal colorings.

Variables: V(c, i) = 3(i - 1) + c + 1 for i in [N] and c = 0 (red), 1 (blue), 2 (green); auxiliary variables of the k-sum
gadget follow. Each clause excludes one forbidden monochromatic configuration, so a model is exactly a coloring with the
stated properties (the argument is in the folder's README). cnf_text() writes DIMACS with the header "p cnf <max var>
<clauses>" and one clause per line; its SHA-256 is what src/final_check.py compares against the hashes printed on the
runner that produced the certificates.
"""


def S_of(k):
    """S(3;2,2,k) from arXiv:2612.27463v1, Theorem 1.1 (cited): 9k - 4, or 9k - 5 if k = 1 (mod 5)."""
    return 9 * k - 5 if k % 5 == 1 else 9 * k - 4


def V(c, i):
    return 3 * (i - 1) + c + 1  # c: 0 red, 1 blue, 2 green; i in [1, N]


def base(k, N, with_test=True):
    cl = []
    for i in range(1, N + 1):
        cl.append([V(0, i), V(1, i), V(2, i)])
        cl += [[-V(0, i), -V(1, i)], [-V(0, i), -V(2, i)], [-V(1, i), -V(2, i)]]
    for c in (0, 1):
        for x in range(1, N + 1):
            for y in range(x, N - x + 1):
                cl.append(sorted({-V(c, x), -V(c, y), -V(c, x + y)}))
    if with_test:
        for z in range(1, N + 1):
            if 2 + (k - 2) * z > N:
                break
            for x in range(1, N + 1):
                for y in range(x, N + 1):
                    t = x + y + (k - 2) * z
                    if t > N:
                        break
                    cl.append(sorted({-V(2, x), -V(2, y), -V(2, z), -V(2, t)}))
    return cl


def ksum_clauses(k, N, cl, labels=None):
    """Append the "some sum of k green integers is green" gadget to cl. reach(j, s): s is a sum of j green integers;
    reach(j, s) -> OR_a p(j, s, a), p(j, s, a) -> reach(j - 1, s - a) and G_a; finally OR_t q(t), q(t) -> reach(k, t) and
    G_t. If labels is a dict, it records what each auxiliary variable stands for (used only by the gate's controls)."""
    top = 3 * N

    def new():
        nonlocal top
        top += 1
        return top

    reach = {(1, s): V(2, s) for s in range(1, N + 1)}  # reach(j, s): s is a sum of j green elements
    for j in range(2, k + 1):
        for s in range(j, N + 1):
            r = new()
            reach[(j, s)] = r
            if labels is not None:
                labels[r] = ("reach", j, s)
            ors = []
            for a in range(1, s - (j - 1) + 1):
                if (j - 1, s - a) not in reach:
                    continue
                p = new()
                ors.append(p)
                if labels is not None:
                    labels[p] = ("p", j, s, a)
                cl.append([-p, reach[(j - 1, s - a)]])
                cl.append([-p, V(2, a)])
            cl.append([-r] + ors)
    qs = []
    for t in range(k, N + 1):
        q = new()
        qs.append(q)
        if labels is not None:
            labels[q] = ("q", t)
        cl.append([-q, reach[(k, t)]])
        cl.append([-q, V(2, t)])
    cl.append(qs)
    return cl


def suff(k, N=None, with_test=True):
    return base(k, S_of(k) if N is None else N, with_test)


def ext(k, with_test=True, labels=None):
    N = S_of(k) - 1
    return ksum_clauses(k, N, base(k, N, with_test), labels)


def cnf_text(cl):
    nv = max(abs(l) for c in cl for l in c)
    return f"p cnf {nv} {len(cl)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in cl)


if __name__ == "__main__":
    import sys
    if len(sys.argv) != 3 or sys.argv[1] not in ("suff", "ext"):
        sys.exit("usage: encode.py suff|ext K   (writes DIMACS to stdout)")
    k = int(sys.argv[2])
    sys.stdout.write(cnf_text(suff(k) if sys.argv[1] == "suff" else ext(k)))
