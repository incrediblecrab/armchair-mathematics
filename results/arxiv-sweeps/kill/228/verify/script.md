```python
import ast
import json
import operator
import re
from math import factorial

import sympy as S


WITNESS = r'''{
  "ground_field": "Q",
  "variables": ["a0", "a1", "a2", "a3", "p=a4", "q=a5"],
  "D_on_variables": ["a1*a2", "a2*a3", "a3*p", "p*q", "0", "0"],
  "local_slice": "a3",
  "slice_after_localization": "a3/(p*q)",
  "L_p": "Q(q,2*q*a2-a3^2,-a2^2)",
  "L_q": "Q(p,-a3^2,2*p*a1-a2^2)",
  "W": "sum_{k=0}^7 (-a3/(p*q))^k D^k(a0)/k!",
  "residue_encoding": "[rational coefficient, exponents in variable order]",
  "choices": [
    {"u": "W", "rho": 4,
     "p": {"pole_order": 2, "residue_terms": [
       ["1/35", [0,0,0,7,0,-4]], ["-1/5", [0,0,1,5,0,-3]],
       ["1/3", [0,0,2,3,0,-2]]], "degree": 4},
     "q": {"pole_order": 4, "residue_terms": [
       ["1/35", [0,0,0,7,-2,0]]], "degree": 2}},
    {"u": "W+p^(-3)+q^(-1)", "rho": 2,
     "p": {"pole_order": 3, "residue_terms": [
       ["1", [0,0,0,0,0,0]]], "degree": 1},
     "q": {"pole_order": 4, "residue_terms": [
       ["1/35", [0,0,0,7,-2,0]]], "degree": 2}}
  ]
}'''


class InvalidWitness(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise InvalidWitness(reason)


def expression(text, names):
    ops = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
           ast.Div: operator.truediv, ast.Pow: operator.pow}

    def read(node):
        if isinstance(node, ast.Name) and node.id in names:
            return names[node.id]
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return S.Integer(node.value)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -read(node.operand)
        if isinstance(node, ast.BinOp) and type(node.op) in ops:
            return ops[type(node.op)](read(node.left), read(node.right))
        raise InvalidWitness("An expression is outside the witness arithmetic grammar.")

    return read(ast.parse(text.strip().replace("^", "**"), mode="eval").body)


def residue_degree(r, gens, coords):
    # The generators have already been checked algebraically independent.
    # In characteristic zero, an increase in Jacobian rank detects transcendence.
    if S.Matrix(gens + (r,)).jacobian(coords).rank() > len(gens):
        return 0
    if r.is_Rational:
        return 1

    fixed = tuple(g for g in gens if g.is_Symbol)
    others = tuple(g for g in gens if not g.is_Symbol)
    params = S.symbols("b:" + str(len(others)))
    field = S.QQ.frac_field(*(fixed + params))
    xs = tuple(x for x in coords if x not in fixed)

    # Identifying each parameter with its generator and passing to their
    # fraction field localizes the coordinate ring, so normal forms test
    # identities over exactly L, not over a numerical specialization.
    relations = [g - b for g, b in zip(others, params)]
    gb = S.groebner(relations, *xs, order="lex", domain=field)
    n, d = r.as_numer_denom()
    require(d.free_symbols <= set(fixed),
            "The residue denominator was not certified to lie in the base field.")
    h = gb.reduce(n)[1]  # L(n) = L(r), since d is nonzero in L.

    # The first dependent power gives the minimal polynomial degree.
    pivots = {}
    power = S.Integer(1)
    while True:
        row = S.Poly(power, *xs, domain=field)
        while not row.is_zero:
            lead = row.monoms()[0]
            if lead not in pivots:
                pivots[lead] = row.monic()
                break
            row -= pivots[lead].mul_ground(row.LC())
        if row.is_zero:
            return len(pivots)
        power = gb.reduce(power * h)[1]


def check(data):
    require(data["ground_field"] == "Q", "The ground field is not rational.")
    aliases = [v.split("=") for v in data["variables"]]
    xs = tuple(S.Symbol(group[0]) for group in aliases)
    names = {name: x for group, x in zip(aliases, xs) for name in group}
    a0, a1, a2, a3, p, q = xs
    images = [expression(e, names) for e in data["D_on_variables"]]
    require(len(images) == len(xs) and all(
        e.is_polynomial(*xs) and e.free_symbols <= set(xs[i + 1:])
        for i, e in enumerate(images)),
        "The images do not define a strictly triangular polynomial derivation.")

    def D(e):
        return S.cancel(sum(dx * S.diff(e, x) for x, dx in zip(xs, images)))

    s = expression(data["local_slice"], names)
    f = D(s)
    t = expression(data["slice_after_localization"], names)
    require(f != 0 and D(f) == 0 and S.cancel(t - s/f) == 0 and D(t) == 1,
            "The claimed local slice fails the slice identities.")

    m = re.fullmatch(r"sum_\{k=0\}\^(\d+) \((.+)\)\^k D\^k\((\w+)\)/k!", data["W"])
    require(m is not None, "The slice-sum formula is not recognized.")
    weight = expression(m[2], names)
    term = expression(m[3], names)
    require(S.cancel(weight + t) == 0, "The sum does not use the negative slice.")
    W = S.Integer(0)
    for k in range(int(m[1]) + 1):
        W += weight**k * term / factorial(k)
        term = D(term)
    names["W"] = S.cancel(W)
    require(term == 0 and D(names["W"]) == 0,
            "The slice sum does not terminate as claimed or is not invariant.")

    # For the coefficient ring omitting a0, inverting pq gives the polynomial
    # line in a3 over Q[p,q,b,c,1/(pq)]: recover a2=(b+a3^2)/(2q), then
    # a1=(c+a2^2)/(2p). Thus its localized kernel omits a3. Independence
    # of the three surviving generators modulo each prime, checked below,
    # implies divisibility by that prime already in Q[p,q,b,c]; consequently
    # intersecting the localized kernel with the coefficient ring adds nothing.
    b, c = 2*q*a2 - a3**2, 2*p*a1 - a2**2
    kernel_gens = (p, q, b, c)
    require(D(a3) == p*q and all(D(g) == 0 for g in kernel_gens),
            "The proposed coefficient-kernel presentation fails the derivation check.")
    fields = {}
    for prime in (p, q):
        spec = re.fullmatch(r"Q\((.+)\)", data["L_" + str(prime)])
        require(spec is not None, "A coefficient residue field is malformed.")
        gens = tuple(expression(e, names) for e in spec[1].split(","))
        expected = tuple(g.subs(prime, 0) for g in kernel_gens if g != prime)
        coords = tuple(x for x in xs if x != prime)
        require(gens == expected and S.Matrix(gens).jacobian(coords).rank() == len(gens),
                f"The specified field at {prime} failed coefficient-kernel verification.")
        fields[prime] = (gens, coords)

    rhos = []
    for choice in data["choices"]:
        u = S.cancel(expression(choice["u"], names))
        require(D(u) == 0, "A proposed pole element is not invariant.")
        num, den = u.as_numer_denom()
        factors = S.factor_list(den, *xs)[1]
        require(factors and {str(d) for d, _ in factors} == set(choice) - {"u", "rho"},
                "The reported divisor list differs from the reduced denominator.")
        degrees = []
        for prime, order in factors:
            require(prime in fields, "A denominator prime has no specified field.")
            claim = choice[str(prime)]
            other = S.cancel(den / prime**order)
            n, d = num.subs(prime, 0), other.subs(prime, 0)
            require(n != 0 and d != 0 and order == claim["pole_order"],
                    f"The reported pole order at {prime} is not valid.")
            r = S.cancel(n/d)

            encoded = S.Integer(0)
            for coeff, exps in claim["residue_terms"]:
                require(len(exps) == len(xs) and all(type(e) is int for e in exps),
                        "A residue exponent vector is malformed.")
                encoded += S.Rational(coeff) * S.prod(x**e for x, e in zip(xs, exps))
            require(S.cancel(r - encoded) == 0, f"The residue at {prime} disagrees.")

            degree = residue_degree(r, *fields[prime])
            require(degree == claim["degree"], f"The degree at {prime} disagrees.")
            degrees.append(degree)

            # For the full kernel convention, r is the quotient of these two
            # invariant reductions, with nonzero denominator, hence has degree 1.
            require(D(num) == 0 and D(other) == 0,
                    "Full-kernel membership of a residue was not certified.")

        rhos.append(max(degrees))
        require(rhos[-1] == choice["rho"], "A reported resonance disagrees.")

    return {
        "refutes": len(set(rhos)) > 1,
        "reason": (f"At the same slice the unrestricted pole choices give resonances "
                   f"{rhos[0]} and {rhos[1]} over the stated base fields, whereas both "
                   f"give 1 over the full kernel residue fields.")
    }


if __name__ == "__main__":
    try:
        result = check(json.loads(WITNESS))
    except InvalidWitness as exc:
        result = {"refutes": False, "reason": str(exc)}
    print(json.dumps(result))
```
