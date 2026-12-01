```python
import json
import re
from collections import Counter
from itertools import product

from sympy import Dummy, Symbol, expand, eye, zeros


WITNESS = r'''{"field": "C", "variables": ["x", "y", "z"], "relation": "x^2 + y^3 + z^7", "weights": [21, 14, 6], "relation_degree": 42, "a": 1, "T": {"M": "kernel of (x,y,z): direct sum_i R(-w_i) -> R", "index_box": [[0, 0], [0, 1], [0, 5]], "construction": "For every integer u in the inclusive box, take one M(-sum_i u_i*w_i)[sum_i u_i] and form their direct sum."}, "stable_End_dimension": 33}'''


def check(data):
    names = tuple(data["variables"])
    w = tuple(data["weights"])
    if data["field"] != "C" or len(set(names)) != 3 or len(names) != len(w) or len(w) != 3:
        raise ValueError("This checker expects a three-variable presentation over C")
    if any(type(t) is not int or t <= 0 for t in w):
        return False, "The variable weights do not define a positive grading."

    powers = {}
    for term in data["relation"].split("+"):
        m = re.fullmatch(r"\s*([A-Za-z_]\w*)\s*\^\s*(\d+)\s*", term)
        if not m or m[1] in powers:
            raise ValueError("Expected a sum of distinct monic pure powers")
        powers[m[1]] = int(m[2])
    if set(powers) != set(names) or min(powers.values()) < 2:
        raise ValueError("Expected one nonlinear pure power per variable")

    p = tuple(powers[name] for name in names)
    x = tuple(Symbol(name) for name in names)
    f = sum(v**e for v, e in zip(x, p))
    degrees = {e * t for e, t in zip(p, w)}
    if len(degrees) != 1:
        return False, "The relation is not homogeneous for the supplied weights."
    degree = degrees.pop()

    # A nonzero hypersurface equation is regular in the polynomial ring P.
    # Applying Hom(-, P(-sum(w))) to P(-degree) --f--> P gives the
    # canonical module R(degree-sum(w)); in particular R is Gorenstein.
    dim = len(x) - 1
    a = degree - sum(w)
    if a < 0:
        return False, f"The canonical shift is a(R)={a}, which is negative."
    jac = tuple(f.diff(v) for v in x)
    if any(g != e * v**(e - 1) for v, e, g in zip(x, p, jac)):
        raise ArithmeticError("Pure-power Jacobian certificate failed")
    # In characteristic zero these derivatives force every variable into
    # any singular prime, so only R_+ can be singular; positivity gives R_0=C.

    spec = data["T"]
    if spec["M"] != f"kernel of ({','.join(names)}): direct sum_i R(-w_i) -> R":
        raise ValueError("Unsupported module constructor")
    if spec["construction"] != (
        "For every integer u in the inclusive box, take one "
        "M(-sum_i u_i*w_i)[sum_i u_i] and form their direct sum."
    ):
        raise ValueError("Unsupported summand constructor")
    box = spec["index_box"]
    if len(box) != len(w):
        raise ValueError("Wrong index-box dimension")
    summands = [(sum(k * t for k, t in zip(u, w)), sum(u))
                for u in product(*(range(lo, hi + 1) for lo, hi in box))]

    # Fold the Koszul differential: contract by (x_i), and wedge on the
    # left by (x_i^(p_i-1)). A mask indexes an exterior basis vector.
    subsets = [tuple(i for i in range(len(x)) if s & (1 << i))
               for s in range(1 << len(x))]
    D = zeros(len(subsets))
    for s, S in enumerate(subsets):
        for i, v in enumerate(x):
            sign = (-1)**sum(j < i for j in S)
            D[s ^ (1 << i), s] = sign * (v if i in S else v**(p[i] - 1))
    if any(expand(z) != 0 for z in D * D - f * eye(len(subsets))):
        raise ArithmeticError("The folded differential does not square to f")

    singles = [1 << i for i in range(len(x))]
    even = [s for s, S in enumerate(subsets) if len(S) % 2 == 0]
    row = D.extract([0], singles)
    generators = D.extract(singles, even)
    if tuple(row) != x or any(expand(z - (f if s == 0 else 0)) != 0
                              for s, z in zip(even, row * generators)):
        raise ArithmeticError("The low-degree resolution maps do not match the witness")

    # The columns of generators span M=ker(row) over R: lift a syzygy
    # to P, subtract a multiple of the column lifting f, and what remains
    # is a polynomial-ring Koszul syzygy. Thus M=Omega^2 k is MCM.
    # The full parity maps are exact over R: Dv=fu in P implies v=Du
    # by D^2=f. Truncating the target of the even map to singletons
    # does not enlarge its kernel: a leftover top exterior component is
    # killed by D, hence its coefficient is killed by x[0], regular in R.
    #
    # Consequently the minimal resolution of k has a generator (S,q)
    # in homological degree |S|+2q and internal degree w(S)+degree*q,
    # q>=0. These degrees homogenize the contraction and wedge entries;
    # all entries vanish in k. From homological degree 2 the free terms
    # repeat, with Omega^2 M = M(-degree).
    #
    # For m>=3, stable Hom(M,M(t)[m]) = Ext^m_gr(k,k(t)): shifting
    # twice in each argument identifies both with Ext^{m-2}_gr(M,k(t)).
    # Target shifting uses Ext^{>0}(M,free)=0 (the transposed factorization).
    # Periodicity therefore extends the same count to all m by taking
    # q in Z: adding 2 to m adds degree to the required generator degree.
    basis = [(len(S), sum(w[i] for i in S)) for S in subsets]
    hom = Counter()
    for b, h in summands:          # source M(-b)[h]
        for c, j in summands:      # target M(-c)[j+n]
            for size, weight in basis:
                q, rem = divmod(c - b - weight, degree)
                if rem == 0:
                    hom[size + 2 * q + h - j] += 1
    for n in sorted(hom):
        if n != 0:
            return False, f"The stable self-Hom in shift {n} has dimension {hom[n]}."

    # Stabilize any finite graded L by Omega^2(L)[2]. The horseshoe
    # construction sends short exact sequences to triangles modulo frees.
    # For k(-b) this is M(-b)[2], so membership in thick(T) is periodic
    # in b modulo degree. For each i, R is monic in x_i and free over
    # B_i=C[x_j : j!=i]. Thus killing the other two variables is a
    # regular sequence, giving a perfect quotient C[x_i]/(x_i^p_i).
    # Its power filtration has the indicated factors in order. If all
    # but an endpoint are known, the quotient or submodule built from
    # them is known, and the triangle with the perfect module gives the endpoint.
    known = {b % degree for b, _ in summands}
    while True:
        before = len(known)
        for t, e in zip(w, p):
            for b in range(degree):
                line = [(b + r * t) % degree for r in range(e)]
                if all(k in known for k in line[:-1]):
                    known.add(line[-1])
                if all(k in known for k in line[1:]):
                    known.add(line[0])
        if len(known) == before:
            break
    if len(known) != degree:
        raise ArithmeticError("The filtration certificate did not establish all residue shifts")

    # Certify why these residue-field shifts suffice for EVERY MCM N.
    # N is graded free over B_i: the two parameters are N-regular, so
    # its minimal B_i-free resolution has no positive Tor with C.
    # With U=x_i on the left and V=x_i on the right of R tensor_{B_i} N,
    # norm(U,V) below sends n to norm(U,V)(1 tensor n). The first identity
    # makes this R-linear; multiplication back gives the second identity.
    # Thus each checked derivative acts by zero stably, through a graded
    # free module (with the internal shift given by its degree).
    V = Dummy("V")
    for v, e, g in zip(x[1:], p[1:], jac[1:]):
        norm = sum(v**r * V**(e - 1 - r) for r in range(e))
        if expand((v - V) * norm - f + f.subs(v, V)) != 0 or norm.subs(V, v) != g:
            raise ArithmeticError("The universal free-factorization identity failed")

    # The two checked powers form an N-regular parameter sequence since
    # R is finite free over C[x[1],x[2]]. Successively quotienting N by
    # them gives two cone triangles after stabilization. Both maps are
    # zero: after the first split, the second acts on shifts of N by
    # naturality. Hence N is a summand of the stabilized final quotient,
    # which has finite length and a graded filtration by the known k(-b)'s.
    return True, (f"The isolated graded Gorenstein hypersurface has dimension {dim} "
                  f"and a(R)={a}, while T generates and its stable self-Homs are "
                  f"concentrated in degree zero with dimension {hom[0]}.")


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
