```python
from collections import Counter
from pysat.solvers import Solver

class CNF:
    def __init__(self):
        self.n, self.cs, self.tags = 0, [], {}
        self.one = self.bit()
        self.clause(self.one)

    def bit(self):
        self.n += 1
        return self.n

    def clause(self, *lits):
        assert 1 <= len(lits) <= 3
        self.cs.append(lits + (lits[-1],) * (3 - len(lits)))

    def meet(self, p, q):
        if p == -self.one or q == -self.one or p == -q:
            return -self.one
        if p == self.one or p == q:
            return q
        if q == self.one:
            return p
        o = self.bit()
        self.clause(-o, p)
        self.clause(-o, q)
        self.clause(o, -p, -q)
        return o

    def all(self, lits):
        z = self.one
        for p in lits:
            z = self.meet(z, p)
        return z

    def any(self, lits):
        return -self.all(-p for p in lits)

    def copy_weight(self, p, w):
        o = self.bit()
        self.clause(-o, p)
        self.clause(o, -p)
        self.tags[o] = w

    def code(self, width, choices):
        bits = [self.bit() for _ in range(width)]
        eq = [self.all(b if k >> j & 1 else -b for j, b in enumerate(bits))
              for k in range(choices)]
        return bits, eq

def compile_parse(gates, D, r):
    # Input gate types: c integer, x variable name, y witness index, + or *.
    f = CNF()
    y = [f.bit() for _ in range(r)]
    s = len(gates)
    const = []
    for op, *a in gates:
        if op == "c": v = a[0]
        elif op in ("x", "y"): v = 0
        elif op == "+": v = const[a[0]] + const[a[1]]
        elif op == "*": v = const[a[0]] * const[a[1]]
        else: raise ValueError(op)
        const.append(v)

    # (expected gate/degree, token, ordered children, guard, weight).
    rules = []
    for i, (op, *a) in enumerate(gates):
        rules.append(((i, 0), 0, (), f.one, const[i]))
        for k in range(1, D + 1):
            def rule(t, children, guard=f.one, weight=None):
                rules.append(((i, k), t, children, guard, weight))
            if op == "x" and k == 1: rule(0, (), weight=a[0])
            if op == "y" and k == 1: rule(0, (), guard=y[a[0]])
            if op == "+":
                for t in (0, 1): rule(t, ((a[t], k),))
            if op == "*":
                u, v = a
                rule(0, ((v, k),), weight=const[u])
                rule(k, ((u, k),), weight=const[v])
                for t in range(1, k):
                    rule(t, ((u, t), (v, k-t)))

    Q = [(i, k) for i in range(s) for k in range(D+1)]
    H, N, width = max(1, D), max(1, s*D), max(1, D.bit_length())
    rootbits, root = f.code(width, D+1)
    inputbits = y + rootbits
    valid = [f.any(root)]
    stack = [{q: root[q[1]] if j == 0 and q[0] == s-1 else -f.one for q in Q}
             for j in range(H)]
    for _ in range(N):
        bits, eq = f.code(width, max(2, D+1))
        inputbits.extend(bits)
        # Empty stack: only the all-zero token is legal.
        moves = [(f.meet(-f.any(stack[0].values()), eq[0]), ())]
        for q, t, children, guard, weight in rules:
            z = f.all((stack[0][q], eq[t], guard))
            moves.append((z, children))
            if weight is not None:
                f.copy_weight(z, weight)
        arity = [f.any(z for z, ch in moves if len(ch) == b) for b in range(3)]
        valid.append(f.any(arity))
        nxt = []
        for j in range(H):
            cell = {}
            for q in Q:
                terms = [z for z, ch in moves if j < len(ch) and ch[j] == q]
                for b in range(3):
                    if j >= b and j+1-b < H:
                        terms.append(f.meet(arity[b], stack[j+1-b][q]))
                cell[q] = f.any(terms)
            nxt.append(cell)
        stack = nxt
    valid.append(-f.any(stack[0].values()))
    f.clause(f.all(valid))
    return f, inputbits

def audit(gates, D, r, expected):
    f, inputs = compile_parse(gates, D, r)
    poly, seen, by_witness = Counter(), set(), Counter()
    with Solver(name="g3", bootstrap_with=f.cs) as sat:
        for model in sat.enum_models():
            on = {i for i in model if i > 0}
            record = tuple(b in on for b in inputs)
            assert record not in seen, "non-unique Tseitin extension"
            seen.add(record)
            by_witness[record[:r]] += 1
            scalar, mon = 1, []
            for b, w in f.tags.items():
                if b in on:
                    if isinstance(w, str): mon.append(w)
                    else: scalar *= w
            poly[tuple(sorted(mon))] += scalar
    result = {k:v for k,v in poly.items() if v}
    assert result == expected, (result, expected)
    print("wires", f.n, "triples", len(f.cs), "models", len(seen),
          "fiber counts", dict(by_witness), "sum", result)

sq = [("x","x"), ("y",0), ("+",0,1), ("*",2,2)]
audit(sq, 2, 1, {("x","x"):2, ("x",):2, ():1})
audit(sq, 2, 2, {("x","x"):4, ("x",):4, ():2})
audit([("x","x"), ("y",0), ("+",0,0), ("+",1,1), ("*",2,3)],
      2, 1, {("x",):4})
audit([("c",2), ("c",3), ("*",0,1), ("x","x"), ("+",2,3), ("*",4,4)],
      2, 1, {():72, ("x",):24, ("x","x"):2})
```
